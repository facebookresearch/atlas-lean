/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Weight.FiniteStarDomain
public import MathlibExt.Analysis.CStarAlgebra.Weight.PreInnerProduct
public import MathlibExt.Analysis.CStarAlgebra.Weight.PreGNSNorm
public import MathlibExt.Analysis.CStarAlgebra.Weight.GNSCompletion
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A concrete scalar weight and the registered pre-GNS/completed GNS structures

The actual positive continuous functional is four times the identity on
ℂ. Its weight has q(z)=4(re(z)²+im(z)²). The GNS image of 1 has norm 2,
while the ambient complex norm of 1 is 1. The nonreal polarization
P(1,i)=4i also tests the convention linear in the second argument.
No norm or inner-product dictionary is supplied by this test fixture.
-/

noncomputable section
open CStarAlgebra.ScalarWeight
open scoped NNReal ENNReal InnerProductSpace

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

namespace MathlibExtTest.WeightScalarGNS

private theorem re_nonneg_of_nonneg (z : ℂ) (hz : 0 ≤ z) : 0 ≤ z.re := by
  rw [StarOrderedRing.nonneg_iff] at hz
  induction hz using AddSubmonoid.closure_induction with
  | mem a ha =>
      obtain ⟨x, rfl⟩ := ha
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg x.re, sq_nonneg x.im]
  | zero => simp
  | add a b ha hb hpa hpb =>
      simpa only [Complex.add_re] using add_nonneg hpa hpb

private def scalarTraceFunctional : ℂ →P[ℂ] ℂ :=
  (4 : ℕ) • PositiveContinuousLinearMap.id ℂ ℂ

private theorem scalarTraceFunctional_apply (z : ℂ) :
    scalarTraceFunctional z = (4 : ℂ) * z := by
  change (4 : ℕ) • z = (4 : ℂ) * z
  norm_num [nsmul_eq_mul]

private def scalarTraceWeight : Weight ℂ where
  value a := ENNReal.ofReal ((scalarTraceFunctional (a : ℂ)).re)
  zero_value := by
    change ENNReal.ofReal ((scalarTraceFunctional 0).re) = 0
    simp
  add_value a b := by
    change ENNReal.ofReal ((scalarTraceFunctional ((a : ℂ) + (b : ℂ))).re) = _
    rw [map_add, Complex.add_re]
    exact ENNReal.ofReal_add
      (re_nonneg_of_nonneg _ (scalarTraceFunctional.map_nonneg a.property))
      (re_nonneg_of_nonneg _ (scalarTraceFunctional.map_nonneg b.property))
  smul_value r a := by
    change ENNReal.ofReal ((scalarTraceFunctional ((r : ℝ) • (a : ℂ))).re) = _
    rw [PositiveContinuousLinearMap.map_smul_of_tower]
    rw [Complex.smul_re, smul_eq_mul]
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (ENNReal.ofReal_mul (p := (r : ℝ))
        (q := (scalarTraceFunctional (a : ℂ)).re) r.property)

private theorem square_value (z : ℂ) :
    scalarTraceWeight.value (leftSquare z) =
      ENNReal.ofReal (4 * (z.re ^ 2 + z.im ^ 2)) := by
  change ENNReal.ofReal ((scalarTraceFunctional (star z * z)).re) = _
  rw [scalarTraceFunctional_apply]
  congr 1
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  norm_num; ring

private theorem square_value_lt_top (z : ℂ) :
    scalarTraceWeight.value (leftSquare z) < ⊤ := by
  rw [square_value]
  exact ENNReal.ofReal_lt_top

private def finiteVector (z : ℂ) : scalarTraceWeight.finiteSquareSubmodule :=
  ⟨z, square_value_lt_top z⟩

private def preVector (z : ℂ) : scalarTraceWeight.PreGNS :=
  scalarTraceWeight.preGNSLinearEquiv.symm (finiteVector z)

private def finiteStarVector (z : ℂ) : scalarTraceWeight.FiniteStarSquareCarrier :=
  ⟨z, square_value_lt_top z, by
    have h : rightSquare z = leftSquare z := Subtype.ext (mul_comm z (star z))
    rw [h]
    exact square_value_lt_top z⟩

private theorem finiteSquareValue_apply (x : scalarTraceWeight.finiteSquareSubmodule) :
    scalarTraceWeight.finiteSquareValue x = 4 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) := by
  change (scalarTraceWeight.value (leftSquare (x : ℂ))).toReal = _
  rw [square_value, ENNReal.toReal_ofReal]
  positivity

private theorem finiteVector_one_value :
    scalarTraceWeight.finiteSquareValue (finiteVector 1) = 4 := by
  rw [finiteSquareValue_apply]
  norm_num [finiteVector]

private theorem finiteVector_one_I_inner :
    scalarTraceWeight.finiteSquarePolarInner (finiteVector 1) (finiteVector Complex.I) =
      (4 : ℂ) * Complex.I := by
  apply Complex.ext <;>
    norm_num [Weight.finiteSquarePolarInner, Weight.finiteSquarePolarRe,
      finiteSquareValue_apply, finiteVector, Complex.mul_re, Complex.mul_im]

example : Star scalarTraceWeight.FiniteStarSquareCarrier := inferInstance

example : InvolutiveStar scalarTraceWeight.FiniteStarSquareCarrier := inferInstance

example : ((star (finiteStarVector Complex.I) :
    scalarTraceWeight.FiniteStarSquareCarrier) : ℂ) = -Complex.I := by
  rw [Weight.finiteStarSquareCarrier_star_coe]
  simp [finiteStarVector]

example : star (star (finiteStarVector Complex.I)) = finiteStarVector Complex.I :=
  star_star _

example : AddCommGroup scalarTraceWeight.PreGNS := inferInstance

example : Module ℂ scalarTraceWeight.PreGNS := inferInstance

example : scalarTraceWeight.preGNSPreInnerProduct.inner (preVector 1) (preVector Complex.I) =
    scalarTraceWeight.finiteSquarePolarInner (finiteVector 1) (finiteVector Complex.I) := by
  change scalarTraceWeight.finiteSquarePolarInner
    (scalarTraceWeight.preGNSLinearEquiv (preVector 1))
    (scalarTraceWeight.preGNSLinearEquiv (preVector Complex.I)) = _
  simp only [preVector, LinearEquiv.apply_symm_apply]

example : SeminormedAddCommGroup scalarTraceWeight.PreGNS := inferInstance

example : InnerProductSpace ℂ scalarTraceWeight.PreGNS := inferInstance

example : ⟪preVector 1, preVector Complex.I⟫_ℂ = (4 : ℂ) * Complex.I := by
  rw [Weight.preGNS_inner]
  simpa only [preVector, LinearEquiv.apply_symm_apply] using finiteVector_one_I_inner

private theorem preVector_one_norm : ‖preVector 1‖ = 2 := by
  have hsq := scalarTraceWeight.preGNS_norm_sq (preVector 1)
  have hvalue : scalarTraceWeight.finiteSquareValue
      (scalarTraceWeight.preGNSLinearEquiv (preVector 1)) = 4 := by
    simpa only [preVector, LinearEquiv.apply_symm_apply] using finiteVector_one_value
  rw [hvalue] at hsq
  have hnonneg := norm_nonneg (preVector 1)
  nlinarith

example : ‖preVector 1‖ = 2 := preVector_one_norm

example : ‖(1 : ℂ)‖ = 1 := norm_one

example : NormedAddCommGroup scalarTraceWeight.GNS := inferInstance

example : NormedSpace ℂ scalarTraceWeight.GNS := inferInstance

example : InnerProductSpace ℂ scalarTraceWeight.GNS := inferInstance

example : CompleteSpace scalarTraceWeight.GNS := inferInstance

example : scalarTraceWeight.toGNS (preVector 1) =
    (preVector 1 : UniformSpace.Completion scalarTraceWeight.PreGNS) :=
  scalarTraceWeight.toGNS_apply _

example : ‖scalarTraceWeight.toGNS (preVector 1)‖ = 2 := by
  rw [Weight.toGNS_norm]
  exact preVector_one_norm

example : scalarTraceWeight.gnsMap (finiteVector 1) =
    scalarTraceWeight.toGNS (preVector 1) := rfl

example : ‖scalarTraceWeight.gnsMap (finiteVector 1)‖ = 2 := by
  rw [Weight.gnsMap_apply, Weight.toGNS_norm]
  exact preVector_one_norm

example : ‖scalarTraceWeight.gnsMap (finiteVector 1)‖ ^ 2 = 4 := by
  rw [Weight.gnsMap_norm_sq]
  exact finiteVector_one_value

example : ⟪scalarTraceWeight.gnsMap (finiteVector 1),
    scalarTraceWeight.gnsMap (finiteVector Complex.I)⟫_ℂ = (4 : ℂ) * Complex.I := by
  rw [Weight.gnsMap_inner]
  exact finiteVector_one_I_inner

example : scalarTraceWeight.gnsMap 0 = 0 := map_zero _

end MathlibExtTest.WeightScalarGNS
