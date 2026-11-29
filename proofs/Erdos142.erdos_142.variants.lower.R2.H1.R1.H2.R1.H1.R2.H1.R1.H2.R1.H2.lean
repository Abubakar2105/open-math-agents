import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R2.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R2.H1.R1.H2.R1
-- Credit: @Abubakar2105
-- Each term of a cyclic AP in the image has a unique lift in S; consecutive lifts differ by the
-- unique integer representative of the common difference in (-p/2, p/2), so the lifts form an
-- integer AP (reversed if the step is negative).

/-- Integers congruent mod `p` and closer than `p` are equal. -/
private lemma int_eq_of_cast_eq {p : ℕ} {u v : ℤ} (h : (u : ZMod p) = v)
    (huv : |u - v| < p) : u = v := by
  have hd : (p : ℤ) ∣ u - v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h, sub_self]
  have := Int.eq_zero_of_abs_lt_dvd hd huv
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro k N p hk hp hNp S hS hfree
  rintro ⟨a, d, hd, hmem⟩
  have hex : ∀ i : ℕ, ∃ x : ℕ, i < k → x ∈ S ∧ (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hmem i hi)
      exact ⟨x, fun _ => ⟨hx, hxe⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose s hs using hex
  have hrange : ∀ i, i < k → 1 ≤ s i ∧ s i ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hs i hi).1)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, δ = (s 1 : ℤ) - s 0 := ⟨_, rfl⟩
  have hdδ : d = ((δ : ℤ) : ZMod p) := by
    have h0 := (hs 0 (by omega)).2
    have h1 := (hs 1 (by omega)).2
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at h0 h1
    rw [hδ]
    push_cast
    rw [h0, h1]
    ring
  have hstep : ∀ i, i + 1 < k → (s (i + 1) : ℤ) = s i + δ := by
    intro i hi
    have hi1 := (hs (i + 1) hi).2
    have hi0 := (hs i (by omega)).2
    have r1 := hrange (i + 1) hi
    have r0 := hrange i (by omega)
    have r1' := hrange 1 (by omega)
    have r0' := hrange 0 (by omega)
    apply int_eq_of_cast_eq (p := p)
    · push_cast
      rw [hi1, hi0, ← hdδ]
      push_cast
      ring
    · rw [abs_lt]
      constructor <;> omega
  have hclosed : ∀ i, i < k → (s i : ℤ) = s 0 + i * δ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [hstep n hn, ih (by omega)]
      push_cast
      ring
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    apply hd
    rw [hdδ]
    simp
  rcases lt_or_gt_of_ne hδ0 with hneg | hpos
  · refine hfree ⟨s (k - 1), (-δ).toNat, by omega, fun i hi => ?_⟩
    have e : ((s (k - 1) + i * (-δ).toNat : ℕ) : ℤ) = s (k - 1 - i) := by
      have e1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have e2 : ((k - 1 - i : ℕ) : ℤ) = (k : ℤ) - 1 - i := by omega
      push_cast
      rw [Int.toNat_of_nonneg (by omega), hclosed (k - 1) (by omega),
        hclosed (k - 1 - i) (by omega), e1, e2]
      ring
    have e' : s (k - 1) + i * (-δ).toNat = s (k - 1 - i) := by exact_mod_cast e
    rw [e']
    exact (hs _ (by omega)).1
  · refine hfree ⟨s 0, δ.toNat, by omega, fun i hi => ?_⟩
    have e : ((s 0 + i * δ.toNat : ℕ) : ℤ) = s i := by
      push_cast
      rw [Int.toNat_of_nonneg hpos.le, hclosed i hi]
    have e' : s 0 + i * δ.toNat = s i := by exact_mod_cast e
    rw [e']
    exact (hs i hi).1
