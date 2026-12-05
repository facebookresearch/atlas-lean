/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace MathlibExtTest.Analysis.Normed.Algebra.ExponentialSplitting

open Asymptotics Filter Topology NormedSpace
open MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting

/-!
# Tests for the Lie product formula over the reals

For commuting real numbers the approximants are exactly `exp (a + b)` for every `n ≠ 0`, which
pins the statement's scaling `(n : ℝ)⁻¹`; the theorem then gives the limit `Real.exp 5` for `2`
and `3`. The operator case applies the theorem, with no `ℚ`-algebra instance, to two
noncommuting coordinate shifts on `ℂ × ℂ`, whose operator algebra is a real Banach algebra by
restriction of scalars from `ℂ`.

For the splitting errors, the commuting real case makes each of the three errors vanish for every
`t`, the commutator correction included; the three estimates are then applied to the same two
shifts, whose commutator is not `0`, so that the correction factor is not `1`.
-/

/-- Commuting case: for real numbers the `n`-th approximant is `exp (a + b)` for every `n ≠ 0`. -/
theorem approximant_eq_of_real (a b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (exp ((n : ℝ)⁻¹ • a) * exp ((n : ℝ)⁻¹ • b)) ^ n = exp (a + b) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [← Real.exp_eq_exp_ℝ, smul_eq_mul, ← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  field_simp

/-- The commuting case agrees with the theorem: the approximants are eventually `exp (a + b)`. -/
example (a b : ℝ) :
    ∀ᶠ n : ℕ in atTop, (exp ((n : ℝ)⁻¹ • a) * exp ((n : ℝ)⁻¹ • b)) ^ n = exp (a + b) :=
  eventually_atTop.mpr ⟨1, fun _ hn => approximant_eq_of_real a b (Nat.one_le_iff_ne_zero.mp hn)⟩

/-- Concrete scalar case of the theorem: the limit for `2` and `3` is `Real.exp 5`. -/
example :
    Tendsto (fun n : ℕ => (exp ((n : ℝ)⁻¹ • (2 : ℝ)) * exp ((n : ℝ)⁻¹ • (3 : ℝ))) ^ n) atTop
      (𝓝 (Real.exp 5)) := by
  have h := tendsto_pow_exp_smul_mul_exp_smul (2 : ℝ) 3
  rwa [show (2 : ℝ) + 3 = 5 by norm_num, ← congrFun Real.exp_eq_exp_ℝ 5] at h

/-- Commuting case: for real numbers the Lie–Trotter error vanishes for every `t`. -/
theorem lie_error_eq_zero_of_real (a b t : ℝ) :
    exp (t • (a + b)) - exp (t • a) * exp (t • b) = 0 := by
  rw [smul_add, exp_add_of_commute (Commute.all _ _), sub_self]

/-- Commuting case: for real numbers the Strang error vanishes for every `t`. -/
theorem strang_error_eq_zero_of_real (a b t : ℝ) :
    exp (t • (a + b)) - exp ((t / 2) • a) * exp (t • b) * exp ((t / 2) • a) = 0 := by
  rw [← exp_add_of_commute (Commute.all _ _), ← exp_add_of_commute (Commute.all _ _), sub_eq_zero]
  congr 1
  simp only [smul_eq_mul]
  ring

/-- Commuting case: the commutator of two real numbers is `0`, so the correction factor is `1`
and the second-order Baker–Campbell–Hausdorff error vanishes for every `t`. -/
theorem bch_error_eq_zero_of_real (a b t : ℝ) :
    exp (t • (a + b)) - exp (t • a) * exp (t • b) * exp (t ^ 2 • ((-2⁻¹ : ℝ) • ⁅a, b⁆)) = 0 := by
  rw [Ring.lie_def, mul_comm a b, sub_self, smul_zero, smul_zero, exp_zero, mul_one]
  exact lie_error_eq_zero_of_real a b t

noncomputable section Operators

private abbrev Operator := (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)

/-- The coordinate shift `(x, y) ↦ (y, 0)`. -/
private def upperShift : Operator :=
  (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)

/-- The coordinate shift `(x, y) ↦ (0, x)`. -/
private def lowerShift : Operator :=
  (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)

/-- The products differ on the vector `(1, 0)`, so these shifts do not commute. -/
private theorem shifts_noncommute : upperShift * lowerShift ≠ lowerShift * upperShift := by
  intro h
  have hfirst := congrArg (fun T : Operator => (T (1, 0)).1) h
  simp [upperShift, lowerShift] at hfirst

/-- The theorem for the noncommuting shifts, in the operator norm, with real scalars. -/
private theorem tendsto_shifts :
    Tendsto (fun n : ℕ =>
      (exp ((n : ℝ)⁻¹ • upperShift) * exp ((n : ℝ)⁻¹ • lowerShift)) ^ n) atTop
      (𝓝 (exp (upperShift + lowerShift))) :=
  tendsto_pow_exp_smul_mul_exp_smul upperShift lowerShift

/-- The commutator of the two shifts is not `0`. -/
private theorem lie_shifts_ne_zero : ⁅upperShift, lowerShift⁆ ≠ 0 := by
  rw [Ring.lie_def]
  exact sub_ne_zero.mpr shifts_noncommute

/-- The first-order Lie–Trotter error for the noncommuting shifts. -/
private theorem isBigO_lie_shifts :
    (fun t : ℝ => exp (t • (upperShift + lowerShift)) -
      exp (t • upperShift) * exp (t • lowerShift)) =O[𝓝 0] (fun t : ℝ => t ^ 2) :=
  isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul upperShift lowerShift

/-- The Strang error for the noncommuting shifts. -/
private theorem isBigO_strang_shifts :
    (fun t : ℝ => exp (t • (upperShift + lowerShift)) -
      exp ((t / 2) • upperShift) * exp (t • lowerShift) * exp ((t / 2) • upperShift))
      =O[𝓝 0] (fun t : ℝ => t ^ 3) :=
  isBigO_exp_smul_add_sub_exp_half_smul_mul_exp_smul_mul_exp_half_smul upperShift lowerShift

/-- The second-order Baker–Campbell–Hausdorff formula for the noncommuting shifts. -/
private theorem isBigO_bch_shifts :
    (fun t : ℝ => exp (t • (upperShift + lowerShift)) -
      exp (t • upperShift) * exp (t • lowerShift) *
        exp (t ^ 2 • ((-2⁻¹ : ℝ) • ⁅upperShift, lowerShift⁆))) =O[𝓝 0] (fun t : ℝ => t ^ 3) :=
  isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul_mul_exp_lie upperShift lowerShift

end Operators

#print axioms approximant_eq_of_real
#print axioms shifts_noncommute
#print axioms tendsto_shifts
#print axioms MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting.tendsto_pow_exp_smul_mul_exp_smul
#print axioms lie_error_eq_zero_of_real
#print axioms strang_error_eq_zero_of_real
#print axioms bch_error_eq_zero_of_real
#print axioms lie_shifts_ne_zero
#print axioms isBigO_lie_shifts
#print axioms isBigO_strang_shifts
#print axioms isBigO_bch_shifts
#print axioms MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting.isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul
#print axioms MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting.isBigO_exp_smul_add_sub_exp_half_smul_mul_exp_smul_mul_exp_half_smul
#print axioms MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting.isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul_mul_exp_lie

end MathlibExtTest.Analysis.Normed.Algebra.ExponentialSplitting
