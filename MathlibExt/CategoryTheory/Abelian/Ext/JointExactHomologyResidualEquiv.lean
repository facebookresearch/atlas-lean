/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualSurjection

/-!
# Earned residual quotient chart for the actual joint cokernel

Original left target-cycle lifts make the right-coordinate class map onto the
actual joint cokernel. Its proved kernel is the right image of the original
left kernel. Native quotient-by-kernel equivalence therefore gives the residual
quotient chart and its inverse obstruction map, without a chosen linear lift,
expected comparison isomorphism, or restricted-map exactness assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)
  (hlift : ∀ z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m,
    ∃ x : coefficientCycles r S m,
      z - exactCoefficientCycleLinearMap F r S m x ∈
        coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m)

/-- **The residual quotient is the actual joint cokernel under original left cycle lifts.**
For coefficient ring `A`, actual `F,G,r,S,m` and the displayed original lifts,
`H_G/G_H(ker F_H)` is linearly equivalent to the actual quotient by `range(F_H,G_H)`.

Source: earned right-class surjectivity, its actual restricted-image kernel, and native quotient.
-/
def jointExactHomologyResidualEquiv :
    ((coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) ≃ₗ[A]
    (((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) :=
  (Submodule.quotEquivOfEq _ _ (jointExactHomologyRightClassMap_kernel F G r S m).symm).trans
    ((jointExactHomologyRightClassMap F G r S m).quotKerEquivOfSurjective
      (jointExactHomologyRightClassMap_surjective F G r S m hlift))

/-- **The earned residual quotient chart retains each original right-coordinate class.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift,y`, the residual class `[y]`
maps to the native original joint cokernel class `[(0,y)]`.

Source: native quotient-kernel representative equations for the actual right class map.
-/
theorem jointExactHomologyResidualEquiv_mk
    (y : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyResidualEquiv F G r S m hlift (Submodule.Quotient.mk y) =
      jointExactHomologyRightClassMap F G r S m y := by
  simp only [jointExactHomologyResidualEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- **An actual target pair has its earned residual common-source obstruction.**
For coefficient ring `A`, actual `F,G,r,S,m` and original left cycle lifts,
the linear map is native joint quotient projection followed by the inverse residual chart.

Source: earned actual residual equivalence and original native joint quotient projection.
-/
def jointExactHomologyLiftObstruction :
    ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) →ₗ[A]
    ((coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :=
  (jointExactHomologyResidualEquiv F G r S m hlift).symm.toLinearMap.comp
    (jointExactHomologyLinearMap F G r S m).range.mkQ

/-- **Any actual left lift computes the residual obstruction by its original right difference.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift,p,h`, `F_H(h)=p.1` gives
the original formula `obstruction(p)=[p.2-G_H(h)]`, with no chosen linear section.

Source: actual residual quotient representatives and the earned one-source subtraction formula.
-/
theorem jointExactHomologyLiftObstruction_of_lift
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)))
    (h : (coefficientHomologyFunctor r m).obj S)
    (hh : exactCoefficientHomologyLinearMap F r S m h = p.1) :
    jointExactHomologyLiftObstruction F G r S m hlift p =
      Submodule.Quotient.mk (p.2 - exactCoefficientHomologyLinearMap G r S m h) := by
  apply (jointExactHomologyResidualEquiv F G r S m hlift).injective
  change jointExactHomologyResidualEquiv F G r S m hlift
    ((jointExactHomologyResidualEquiv F G r S m hlift).symm
      ((jointExactHomologyLinearMap F G r S m).range.mkQ p)) = _
  rw [LinearEquiv.apply_symm_apply, jointExactHomologyResidualEquiv_mk]
  exact (jointExactHomologyRightClassMap_of_lift F G r S m p h hh).symm

/-- **The actual residual obstruction reads each zero-left-coordinate pair as its right class.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift,y`, the original source zero
is a left lift, so the residual value of `(0,y)` is `[y]`.

Source: the earned arbitrary-lift obstruction formula and native zero preservation.
-/
theorem jointExactHomologyLiftObstruction_right
    (y : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyLiftObstruction F G r S m hlift (0, y) = Submodule.Quotient.mk y := by
  simpa only [map_zero, sub_zero] using
    jointExactHomologyLiftObstruction_of_lift F G r S m hlift (0, y) 0 (map_zero _)

/-- **The earned residual obstruction is onto its actual native quotient module.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift`, every residual class has a
right vector representative and hence the actual target-pair preimage `(0,y)`.

Source: native residual quotient surjectivity and earned original right-coordinate formula.
-/
theorem jointExactHomologyLiftObstruction_surjective :
    Function.Surjective (jointExactHomologyLiftObstruction F G r S m hlift) := by
  intro q
  obtain ⟨y, hy⟩ := (jointExactHomologyRightKernelImage F G r S m).mkQ_surjective q
  exact ⟨(0, y), (jointExactHomologyLiftObstruction_right F G r S m hlift y).trans hy⟩

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
