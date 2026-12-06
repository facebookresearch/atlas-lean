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

open Filter Topology NormedSpace
open MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting

/-!
# Tests for the Lie product formula over the reals

For commuting real numbers the approximants are exactly `exp (a + b)` for every `n ≠ 0`, which
pins the statement's scaling `(n : ℝ)⁻¹`; the theorem then gives the limit `Real.exp 5` for `2`
and `3`. The operator case applies the theorem, with no `ℚ`-algebra instance, to two
noncommuting coordinate shifts on `ℂ × ℂ`, whose operator algebra is a real Banach algebra by
restriction of scalars from `ℂ`.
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

end Operators

#print axioms approximant_eq_of_real
#print axioms shifts_noncommute
#print axioms tendsto_shifts
#print axioms MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting.tendsto_pow_exp_smul_mul_exp_smul

end MathlibExtTest.Analysis.Normed.Algebra.ExponentialSplitting
