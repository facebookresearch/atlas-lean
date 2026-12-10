/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.FunctionFieldGenusComparison

namespace FunctionFieldPlacesTest

open MathlibExt.AlgebraicGeometry.FaltingsWanted.AlgebraicGeometry.Faltings
open scoped WithZero

private noncomputable instance ratFuncBundledFunctionField (K : Type*) [Field K] :
    BundledFunctionField K (RatFunc K) where
  toAlgebra := Algebra.id _
  toIsScalarTower := inferInstance
  toFinite := inferInstance

section

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]

private theorem not_mem_inftyValuationSubring :
    (RatFunc.X : RatFunc K) ∉ (RatFunc.inftyValuation K).valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation.X]
  simp

private noncomputable def infinityAlgebra : Subalgebra K (RatFunc K) :=
  { (RatFunc.inftyValuation K).valuationSubring.toSubring.toSubsemiring with
    algebraMap_mem' := fun c ↦ (Valuation.mem_valuationSubring_iff _ _).mpr
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one (RatFunc.inftyValuation K) c) }

private noncomputable def infinityPlace : Place K (RatFunc K) where
  toSubalgebra := infinityAlgebra K
  neg_mem' := (RatFunc.inftyValuation K).valuationSubring.neg_mem _
  mem_or_inv_mem' := (RatFunc.inftyValuation K).valuationSubring.mem_or_inv_mem
  ne_top := by
    intro h
    have hX : (RatFunc.X : RatFunc K) ∈ infinityAlgebra K := by rw [h]; trivial
    exact not_mem_inftyValuationSubring K hX

example :
    {v : Place K (RatFunc K) | (RatFunc.X : RatFunc K) ∉ v}.Finite ∧
      {v : Place K (RatFunc K) | (RatFunc.X : RatFunc K) ∉ v}.Nonempty :=
  ⟨finite_setOf_place_notMem K _, ⟨infinityPlace K, not_mem_inftyValuationSubring K⟩⟩

-- The diagonal map also sends elements with poles to adeles, without modifying their coordinates.
example : Adele.principal K (RatFunc.X : RatFunc K) (infinityPlace K) = RatFunc.X :=
  Adele.principal_apply K _ _

-- A scalar with a pole can take an adele supported at infinity out of the local ring there;
-- it still vanishes at every other place.
private noncomputable def infinityIndicator : Adele K (RatFunc K) := by
  classical
  exact RestrictedProduct.single (fun v : Place K (RatFunc K) ↦ v) (infinityPlace K) 1

example :
    ((RatFunc.X : RatFunc K) • infinityIndicator K) (infinityPlace K) ∉ infinityPlace K ∧
      ∀ w ≠ infinityPlace K, ((RatFunc.X : RatFunc K) • infinityIndicator K) w = 0 := by
  classical
  have coord (v : Place K (RatFunc K)) :
      ((RatFunc.X : RatFunc K) • infinityIndicator K) v = RatFunc.X * infinityIndicator K v := by
    rw [Algebra.smul_def, instAlgebraAdele_algebraMap]
    rfl
  constructor
  · rw [coord, infinityIndicator, RestrictedProduct.single_eq_same, mul_one]
    exact not_mem_inftyValuationSubring K
  · intro w hw
    rw [coord, infinityIndicator, RestrictedProduct.single_eq_of_ne _ _ hw, mul_zero]

-- The indeterminate is not integral at infinity, even though its diagonal represents zero
-- in the genus quotient. Killing only the integral adeles would not kill this vector.
example :
    Adele.principal K (RatFunc.X : RatFunc K) ∉ integralAdele K (RatFunc K) ∧
    Submodule.Quotient.mk (p := integralAdele K (RatFunc K) ⊔
      (IsScalarTower.toAlgHom K (RatFunc K) (Adele K (RatFunc K))).toLinearMap.range)
      (Adele.principal K (RatFunc.X : RatFunc K)) = 0 := by
  refine ⟨fun h ↦ not_mem_inftyValuationSubring K (mem_integralAdele.mp h (infinityPlace K)), ?_⟩
  apply (Submodule.Quotient.mk_eq_zero _).2
  exact Submodule.mem_sup_right ⟨RatFunc.X, rfl⟩

-- Reindexing preserves the distinguished nonintegral coordinate, not just the dimension.
example :
    ¬ (AlgebraicCurve.curvePlaceEquiv (infinityPlace K)).adicValuation
      ((AlgebraicCurve.curveAdeleEquiv (Adele.principal K (RatFunc.X : RatFunc K))).val
        (AlgebraicCurve.curvePlaceEquiv (infinityPlace K))) ≤ 1 := by
  intro h
  simp only [AlgebraicCurve.coe_curveAdeleEquiv_apply, Equiv.symm_apply_apply,
    Adele.principal_apply] at h
  have hp := (AlgebraicCurve.curvePlaceEquiv (infinityPlace K)).adicValuation_le_one_iff.mp h
  have hm := (AlgebraicCurve.curvePlaceEquiv (infinityPlace K)).mem_of_ord_nonneg
    RatFunc.X_ne_zero (hp.resolve_left RatFunc.X_ne_zero)
  rw [AlgebraicCurve.curvePlaceEquiv_toValuationSubring] at hm
  exact not_mem_inftyValuationSubring K hm

end

example (K : Type*) [Field K] (c : K) :
    {v : Place K (RatFunc K) | algebraMap K (RatFunc K) c ∉ v} = ∅ := by
  exact Set.eq_empty_iff_forall_notMem.mpr fun v h ↦ h (v.algebraMap_mem c)

end FunctionFieldPlacesTest
