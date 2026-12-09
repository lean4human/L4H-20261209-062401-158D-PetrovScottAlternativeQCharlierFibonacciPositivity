-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.YoungFibonacci.PetrovScottAltQCharlierPositivity

open D5.S3.Combinatorics.YoungFibonacci.PetrovScottAltQCharlierPositivity in
private theorem aqc_cloneSchur_eq (x y : ℕ → ℝ) (k : ℕ) (w : List ℕ) :
    aqcCloneSchurAux x y k w = sAux x y k w := by
  induction w generalizing k with
  | nil =>
    simp only [aqcCloneSchurAux, sAux]
    rfl
  | cons a w ih =>
    by_cases ha : a = 1
    · subst a
      simpa only [aqcCloneSchurAux, sAux] using ih (k + 1)
    · simp only [aqcCloneSchurAux, sAux, ih 0]
      rfl

private theorem aqc_defined_of_positive (ρ q : ℝ)
    (positive : aqcFibonacciPositive (aqcX ρ q) (aqcY ρ q)) :
    q ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k →
      aqcXDenominator ρ q k ≠ 0 ∧ aqcYDenominator ρ q k ≠ 0 := by
  have yNonzero (n : ℕ) : aqcY ρ q (n + 1) ≠ 0 := by
    have wordPositive := positive (2 :: List.replicate n 1) (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr rfl
      · exact Or.inl (List.eq_of_mem_replicate ha))
    intro hy
    simp [aqcCloneSchurAux, aqcDetB, Nat.add_comm, hy] at wordPositive
  have qNonzero : q ≠ 0 := by
    intro hq
    apply yNonzero 0
    norm_num [aqcY, hq]
  have yDenominatorNonzero (n : ℕ) : aqcYDenominator ρ q (n + 1) ≠ 0 := by
    intro hy
    exact yNonzero n (by simp [aqcY, hy])
  have oddFactorNonzero (n : ℕ) :
      1 + ρ * q ^ (2 * ((n + 1 : ℕ) : ℤ) - 1) ≠ 0 := by
    intro h
    apply yDenominatorNonzero n
    unfold aqcYDenominator
    rw [h]
    simp
  have firstXDenominatorNonzero : aqcXDenominator ρ q 1 ≠ 0 := by
    intro hx
    have wordPositive := positive [1] (by simp)
    simp [aqcCloneSchurAux, aqcDetA, aqcX, hx] at wordPositive
  refine ⟨qNonzero, ?_⟩
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  refine ⟨?_, yDenominatorNonzero n⟩
  cases n with
  | zero => exact firstXDenominatorNonzero
  | succ m =>
    have exponent : 2 * ((m.succ + 1 : ℕ) : ℤ) - 3 =
        2 * ((m + 1 : ℕ) : ℤ) - 1 := by omega
    unfold aqcXDenominator
    rw [exponent]
    exact mul_ne_zero (oddFactorNonzero m) (oddFactorNonzero m.succ)

open D5.S3.Combinatorics.YoungFibonacci.PetrovScottAltQCharlierPositivity in
theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨ρ, q, sourcePositive⟩ := result
  have positive : aqcFibonacciPositive (aqcX ρ q) (aqcY ρ q) := by
    intro w hw
    rw [aqc_cloneSchur_eq]
    exact sourcePositive w hw
  obtain ⟨qNonzero, denominatorsNonzero⟩ := aqc_defined_of_positive ρ q positive
  exact ⟨ρ, q, qNonzero, denominatorsNonzero, positive⟩
