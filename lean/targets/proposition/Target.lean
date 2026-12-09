import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Algebra.Ring.Real

/-- Equation (2.10), with sequence indices starting at 1 and the empty determinant equal to 1. -/
noncomputable def aqcDetA (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin n =>
    if (i : ℕ) = j then x (i + 1)
    else if (j : ℕ) = i + 1 then y (i + 1)
    else if (i : ℕ) = j + 1 then 1 else 0)

/-- Equation (2.10), with first row beginning with y₁ and x₁y₂. -/
noncomputable def aqcDetB (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin (n + 1) =>
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then y 1
    else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then x 1 * y 2
    else if (i : ℕ) = j then x (i + 2)
    else if (j : ℕ) = i + 1 then y (i + 2)
    else if (i : ℕ) = j + 1 then 1 else 0)

/-- Definition 2.5 with k leading ones already read. The weight of a tail is the sum of its letters. -/
noncomputable def aqcCloneSchurAux (x y : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | k, [] => aqcDetA x y k
  | k, 1 :: w => aqcCloneSchurAux x y (k + 1) w
  | k, _ :: u =>
    aqcDetB (fun i => x (i + u.sum)) (fun i => y (i + u.sum)) k *
      aqcCloneSchurAux x y 0 u

/-- Definition 4.1. The word predicate includes the empty word. -/
def aqcFibonacciPositive (x y : ℕ → ℝ) : Prop :=
  ∀ w : List ℕ, (∀ a ∈ w, a = 1 ∨ a = 2) → 0 < aqcCloneSchurAux x y 0 w

noncomputable def aqcXDenominator (ρ q : ℝ) (k : ℕ) : ℝ :=
  (1 + ρ * q ^ (2 * (k : ℤ) - 3)) * (1 + ρ * q ^ (2 * (k : ℤ) - 1))

noncomputable def aqcYDenominator (ρ q : ℝ) (k : ℕ) : ℝ :=
  (1 + ρ * q ^ (2 * (k : ℤ))) * (1 + ρ * q ^ (2 * (k : ℤ) - 1)) ^ 2 *
    (1 + ρ * q ^ (2 * (k : ℤ) - 2))

/-- The x-sequence displayed in Conjecture 6.3, used at positive indices. -/
noncomputable def aqcX (ρ q : ℝ) (k : ℕ) : ℝ :=
  q ^ ((k : ℤ) - 1) *
    (1 + ρ * q ^ ((k : ℤ) - 2) + ρ * q ^ ((k : ℤ) - 1) - ρ * q ^ (2 * (k : ℤ) - 2)) /
      aqcXDenominator ρ q k

/-- The y-sequence displayed in Conjecture 6.3, used at positive indices. -/
noncomputable def aqcY (ρ q : ℝ) (k : ℕ) : ℝ :=
  ρ * q ^ (3 * (k : ℤ) - 2) * (1 - q ^ (k : ℤ)) * (1 + ρ * q ^ ((k : ℤ) - 1)) /
    aqcYDenominator ρ q k

/-- Petrov and Scott, Conjecture 6.3. The displayed formulas must be defined for every k ≥ 1. -/
def wishpool_target_prop : Prop :=
  ∃ ρ q : ℝ, q ≠ 0 ∧
    (∀ k : ℕ, 1 ≤ k → aqcXDenominator ρ q k ≠ 0 ∧ aqcYDenominator ρ q k ≠ 0) ∧
    aqcFibonacciPositive (aqcX ρ q) (aqcY ρ q)
