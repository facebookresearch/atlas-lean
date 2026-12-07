/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.ProjectionValuedMeasure.CFCMeasureCoefficients
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-!
# A nonreal normal CFC coefficient and the empty spectrum

For `T = I • id` on `ℂ`, the coefficient vectors `g = 1` and `h = I` give mass `-I`.
The opposite inner-product convention would give `I`. The coordinate integral also
uses the selected operator, and the zero Hilbert space exercises an empty spectrum.
-/

noncomputable section
open MeasureTheory
open MathlibExt.MeasureTheory
open MathlibExt.Analysis.InnerProductSpace.ProjectionValuedMeasure
open scoped CStarAlgebra InnerProductSpace

namespace NormalCFCCoefficientConventionSmoke

private abbrev operator : ℂ →L[ℂ] ℂ := Complex.I • (1 : ℂ →L[ℂ] ℂ)

private theorem operator_normal : IsStarNormal operator := inferInstance

private abbrev K := spectrum ℂ operator
private abbrev coefficientMeasure :=
  normalCFCCoefficientMeasure operator operator_normal (1 : ℂ) Complex.I

private theorem nonreal_mass :
    complexIntegralDual coefficientMeasure (1 : C(K, ℂ)) = -Complex.I := by
  rw [normalCFCCoefficientMeasure_represents,
    map_one (cfcHom (R := ℂ) operator_normal), one_apply_eq_self,
    RCLike.inner_apply', Complex.conj_I, mul_one]

example :
    complexIntegralDual coefficientMeasure (1 : C(K, ℂ)) = -Complex.I ∧
    complexIntegralDual coefficientMeasure (1 : C(K, ℂ)) ≠ Complex.I := by
  refine ⟨nonreal_mass, ?_⟩
  rw [nonreal_mass]
  intro heq
  have him := congrArg Complex.im heq
  norm_num at him

-- The ambient coordinate function has CFC value T, so its coefficient integral is one.
example : complexIntegralDual coefficientMeasure
    ((ContinuousMap.id ℂ).restrict K) = 1 := by
  rw [normalCFCCoefficientMeasure_represents, cfcHom_id]
  simp only [operator, smul_apply, one_apply_eq_self, smul_eq_mul,
    RCLike.inner_apply', Complex.conj_I, mul_one, neg_mul, Complex.I_mul_I, neg_neg]

private abbrev ZeroH := EuclideanSpace ℂ (Fin 0)
private abbrev zeroOperator := (0 : ZeroH →L[ℂ] ZeroH)

private theorem zeroOperator_normal : IsStarNormal zeroOperator := inferInstance

example : spectrum ℂ zeroOperator = ∅ :=
  spectrum.of_subsingleton (R := ℂ) zeroOperator

-- The public formula accepts every continuous function on the empty spectrum.
example (f : C(spectrum ℂ zeroOperator, ℂ)) :
    complexIntegralDual
      (normalCFCCoefficientMeasure zeroOperator zeroOperator_normal (0 : ZeroH) 0) f = 0 := by
  rw [normalCFCCoefficientMeasure_represents]
  exact inner_zero_left _

end NormalCFCCoefficientConventionSmoke
