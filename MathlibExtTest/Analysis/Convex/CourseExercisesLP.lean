/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.RationalLPCertificate
meta import MathlibExt.Analysis.Convex.RationalLPCertificate
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.NormNum

/-!
# Course exercises: exact rational LP certificates (week 8)

Kernel replays of the week-8 exercises of the automated-mechanism-design course with the
existing checker. Each accepted input is turned into real optimality or a real one-sided bound
by the checker's theorems; each rejected input is rejected by evaluation.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Convex.CourseExercisesLP

open MathlibExt.Analysis.Convex.RationalLPCertificate

/-- Exercise 8.1 data: maximize `x₁ + x₂` s.t. `x₁ + 2x₂ ≤ 4`, `3x₁ + x₂ ≤ 6`, `x ≥ 0`. -/
def A81 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 3, 1]
def b81 : Fin 2 → ℚ := ![4, 6]
def c81 : Fin 2 → ℚ := ![1, 1]
def x81 : Fin 2 → ℚ := ![8 / 5, 6 / 5]
def y81 : Fin 2 → ℚ := ![2 / 5, 1 / 5]

/-- **Exercise 8.1.** The primal `(8/5, 6/5)` and dual `(2/5, 1/5)` are accepted at gap `0`. -/
theorem ex8_1_accepted : checksLPGap 2 2 A81 b81 c81 x81 y81 0 = true := by decide +kernel

/-- **Exercise 8.1, real optimality** over every real feasible point. -/
example := optimal_of_checks_zero 2 2 A81 b81 c81 x81 y81 ex8_1_accepted

/-- **Exercise 8.2.** A feasible but suboptimal primal `(1, 1)`: accepted at gap `4/5`. -/
theorem ex8_2_accepted_gap : checksLPGap 2 2 A81 b81 c81 ![1, 1] y81 (4 / 5) = true := by
  decide +kernel

/-- **Exercise 8.2.** The same pair is rejected at gap `0`. -/
theorem ex8_2_rejected_zero : checksLPGap 2 2 A81 b81 c81 ![1, 1] y81 0 = false := by
  decide +kernel

/-- **Exercise 8.2, real bound.** The gap-`4/5` certificate bounds every real competitor. -/
example := real_feasible_and_gap_le_of_checks 2 2 A81 b81 c81 ![1, 1] y81 (4 / 5)
  ex8_2_accepted_gap

/-- Exercise 8.3 data: maximize `x` s.t. `x ≤ 1`, `x ≤ 3`. -/
def A83 : Matrix (Fin 2) (Fin 1) ℚ := !![1; 1]

/-- **Exercise 8.3.** The dual `(2, -1)` covers the objective column and has value `-1`, below
the feasible primal value `1`; the checker rejects it (here with a generous gap budget). -/
theorem ex8_3_negative_dual :
    (∀ i, (![1] : Fin 1 → ℚ) i ≤ (Matrix.mulVec (Matrix.transpose A83) ![2, -1]) i) ∧
      dotProduct (![1, 3] : Fin 2 → ℚ) ![2, -1] = -1 ∧
      checksLPGap 2 1 A83 ![1, 3] ![1] ![1] ![2, -1] 10 = false := by
  decide +kernel

/-- **Exercise 8.4(b).** The primal `(-1, 0)` satisfies both rows but is rejected (`x ≥ 0`). -/
theorem ex8_4b_malformed :
    (∀ j, (Matrix.mulVec A81 ![-1, 0]) j ≤ b81 j) ∧
      checksLPGap 2 2 A81 b81 c81 ![-1, 0] y81 100 = false := by
  decide +kernel

/-- **Exercise 8.4(a).** With the objective sign reversed the checker certifies the optimum of
`max -x₁ - x₂`, namely the origin: it certifies the program it is given. -/
theorem ex8_4a_reversed : checksLPGap 2 2 A81 b81 ![-1, -1] ![0, 0] ![0, 0] 0 = true := by
  decide +kernel

/-- Independent problem of week 8: an equality written as two rows. -/
def A8I : Matrix (Fin 3) (Fin 2) ℚ := !![1, 1; -1, -1; 1, 0]

/-- **Week 8 independent problem.** `(3/4, 1/4)` with dual `(1, 0, 1)` at gap `0`. -/
theorem ex8_indep_accepted :
    checksLPGap 3 2 A8I ![1, -1, 3 / 4] ![2, 1] ![3 / 4, 1 / 4] ![1, 0, 1] 0 = true := by
  decide +kernel

end MathlibExtTest.Analysis.Convex.CourseExercisesLP
