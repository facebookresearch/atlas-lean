/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualClassCriteria

/-!
# Original source-cycle corrections for the right residual class

Residual class zero has an actual original source-cycle representative whose
left image is a boundary and whose right image corrects the residual cycle.
This is proved using the full original source class map and the actual
restricted right-image witnesses. Adding that correction to an original left
cycle lift gives one shared cycle lift for the two target classes.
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

/-- **Right residual cycle-class zero is an actual left-killed source-cycle correction.**
For coefficient ring `A`, actual `F,G,r,S,m,z',x`, the residual class of
`z'-G_Z(x)` is zero iff a source cycle has left boundary image and corrects that right difference.

Source: earned restricted-image witnesses and actual original source cycle-class representatives.
-/
theorem jointExactHomologyResidualCycleClass_zero_iff
    (z' : coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m)
    (x : coefficientCycles r S m) :
    (jointExactHomologyRightKernelImage F G r S m).mkQ
      ((coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom
        (z' - exactCoefficientCycleLinearMap G r S m x)) = 0 ↔
      ∃ y : coefficientCycles r S m,
        exactCoefficientCycleLinearMap F r S m y ∈
            coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m ∧
          (z' - exactCoefficientCycleLinearMap G r S m x) -
              exactCoefficientCycleLinearMap G r S m y ∈
            coefficientBoundaries (r.map G) (S.map (exactCoefficientFunctor G)) m := by
  rw [Submodule.Quotient.mk_eq_zero, jointExactHomologyRightKernelImage_mem_iff]
  constructor
  · rintro ⟨h, hf, hg⟩
    obtain ⟨y, hy⟩ := coefficientCycleClass_surjective r S m h
    refine ⟨y, ?_, ?_⟩
    · apply (exactCoefficientHomologyLinearMap_class_zero_iff F r S m y).mp
      rw [hy]
      exact hf
    · apply (coefficientCycleClass_eq_iff (r.map G) (S.map (exactCoefficientFunctor G)) m
        (z' - exactCoefficientCycleLinearMap G r S m x) _).mp
      exact hg.symm.trans ((congrArg (exactCoefficientHomologyLinearMap G r S m) hy).symm.trans
        (exactCoefficientHomologyLinearMap_class G r S m y))
  · rintro ⟨y, hy, hy'⟩
    refine ⟨(coefficientCycleClass r S m).hom y, ?_, ?_⟩
    · exact (exactCoefficientHomologyLinearMap_class_zero_iff F r S m y).mpr hy
    · exact (exactCoefficientHomologyLinearMap_class G r S m y).trans
        (((coefficientCycleClass_eq_iff (r.map G) (S.map (exactCoefficientFunctor G)) m
          (z' - exactCoefficientCycleLinearMap G r S m x) _).mpr hy').symm)

/-- **An actual residual source-cycle correction gives the original common-source cycle `x+y`.**
For coefficient ring `A`, actual `F,G,r,S,m,z,z',x,y`, `x` lifts the left cycle,
`F_Z(y)` is a boundary, and `G_Z(y)` corrects the right residual modulo its boundary module.

Source: actual original cycle-map additivity and the two native target class criteria.
-/
theorem jointExactHomologyCommonCycle_of_correction
    (z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m)
    (z' : coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m)
    (x y : coefficientCycles r S m)
    (hx : z - exactCoefficientCycleLinearMap F r S m x ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m)
    (hy : exactCoefficientCycleLinearMap F r S m y ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m)
    (hy' : (z' - exactCoefficientCycleLinearMap G r S m x) -
        exactCoefficientCycleLinearMap G r S m y ∈
      coefficientBoundaries (r.map G) (S.map (exactCoefficientFunctor G)) m) :
    z - exactCoefficientCycleLinearMap F r S m (x + y) ∈
        coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m ∧
      z' - exactCoefficientCycleLinearMap G r S m (x + y) ∈
        coefficientBoundaries (r.map G) (S.map (exactCoefficientFunctor G)) m := by
  constructor
  · apply (coefficientCycleClass_eq_iff (r.map F) (S.map (exactCoefficientFunctor F)) m z _).mp
    have hfy := (coefficientCycleClass_zero_iff (r.map F)
      (S.map (exactCoefficientFunctor F)) m (exactCoefficientCycleLinearMap F r S m y)).mpr hy
    rw [map_add, map_add, hfy, add_zero]
    exact (coefficientCycleClass_eq_iff (r.map F) (S.map (exactCoefficientFunctor F)) m z _).mpr hx
  · apply (coefficientCycleClass_eq_iff (r.map G) (S.map (exactCoefficientFunctor G)) m z' _).mp
    have hgy := (coefficientCycleClass_eq_iff (r.map G) (S.map (exactCoefficientFunctor G)) m
      (z' - exactCoefficientCycleLinearMap G r S m x) _).mpr hy'
    rw [map_sub] at hgy
    rw [map_add, map_add]
    calc
      (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom z' =
        ((coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom z' -
          (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom
            (exactCoefficientCycleLinearMap G r S m x)) +
          (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom
            (exactCoefficientCycleLinearMap G r S m x) := (sub_add_cancel _ _).symm
      _ = (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom
          (exactCoefficientCycleLinearMap G r S m y) +
        (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom
          (exactCoefficientCycleLinearMap G r S m x) := congrArg (fun t => t + _) hgy
      _ = _ := add_comm _ _

/-- **Absence of every actual left-killed correction gives a nonzero residual cycle class.**
For coefficient ring `A`, actual `F,G,r,S,m,z',x`, every original source cycle
with left boundary image fails to correct the right residual modulo its actual boundary module.

Source: the earned original residual zero/correction criterion.
-/
theorem jointExactHomologyResidualCycleClass_nonzero_of_no_correction
    (z' : coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m)
    (x : coefficientCycles r S m)
    (hn : ∀ y : coefficientCycles r S m,
      exactCoefficientCycleLinearMap F r S m y ∈
        coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m →
      (z' - exactCoefficientCycleLinearMap G r S m x) -
          exactCoefficientCycleLinearMap G r S m y ∉
        coefficientBoundaries (r.map G) (S.map (exactCoefficientFunctor G)) m) :
    (jointExactHomologyRightKernelImage F G r S m).mkQ
      ((coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom
        (z' - exactCoefficientCycleLinearMap G r S m x)) ≠ 0 := by
  intro he
  obtain ⟨y, hy, hy'⟩ := (jointExactHomologyResidualCycleClass_zero_iff F G r S m z' x).mp he
  exact hn y hy hy'

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
