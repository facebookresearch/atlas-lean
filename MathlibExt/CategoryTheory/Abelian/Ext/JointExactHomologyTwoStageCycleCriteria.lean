/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyLocalLifting
public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualCycleBoundary

/-!
# Original cycle criteria for primary and secondary lifting

Primary zero of two target cycle classes means one local original left cycle
lift. That lift computes the secondary class by the original right cycle
difference. Secondary zero then means a left-killed original cycle correction,
which produces the shared cycle `x+y`. These are local original criteria and
do not assume surjectivity of the left comparison on all target classes.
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

/-- **Primary zero on actual target cycle classes is one local original left cycle lift.**
For coefficient ring `A`, actual `F,G,r,S,m,z,z'`, the original left cycle
must differ from one actual source cycle image by a left target boundary.

Source: actual primary local homology lift and original source cycle-class representatives.
-/
theorem jointExactHomologyPrimaryProjection_cycle_zero_iff
    (z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m)
    (z' : coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) :
    jointExactHomologyPrimaryProjection F G r S m (Submodule.Quotient.mk
      ((coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom z,
        (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom z')) = 0 ↔
      ∃ x : coefficientCycles r S m,
        z - exactCoefficientCycleLinearMap F r S m x ∈
          coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m := by
  rw [jointExactHomologyPrimaryProjection_zero_iff]
  constructor
  · rintro ⟨h, hh⟩
    obtain ⟨x, hx⟩ := coefficientCycleClass_surjective r S m h
    refine ⟨x, ?_⟩
    apply (coefficientCycleClass_eq_iff (r.map F) (S.map (exactCoefficientFunctor F)) m z _).mp
    exact hh.symm.trans ((congrArg (exactCoefficientHomologyLinearMap F r S m) hx).symm.trans
      (exactCoefficientHomologyLinearMap_class F r S m x))
  · rintro ⟨x, hx⟩
    refine ⟨(coefficientCycleClass r S m).hom x, ?_⟩
    exact (exactCoefficientHomologyLinearMap_class F r S m x).trans
      (((coefficientCycleClass_eq_iff (r.map F) (S.map (exactCoefficientFunctor F)) m z _).mpr
        hx).symm)

/-- **A local original left cycle lift computes the actual secondary cycle-difference class.**
For coefficient ring `A`, actual `F,G,r,S,m,z,z',x`, the displayed primary-zero
predicate and local left boundary lift give the right class of `z'-G_Z(x)`
modulo the residual image.

Source: actual local secondary formula and original exact cycle-class comparison equations.
-/
theorem jointExactHomologySecondaryClass_cycle_formula
    (z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m)
    (z' : coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m)
    (hp : jointExactHomologyPrimaryProjection F G r S m (Submodule.Quotient.mk
      ((coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom z,
        (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom z')) = 0)
    (x : coefficientCycles r S m)
    (hx : z - exactCoefficientCycleLinearMap F r S m x ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m) :
    jointExactHomologySecondaryClass F G r S m
      (jointExactHomologyPrimaryKernelClass F G r S m
        ((coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom z,
          (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom z') hp) =
      (jointExactHomologyRightKernelImage F G r S m).mkQ
        ((coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom
          (z' - exactCoefficientCycleLinearMap G r S m x)) := by
  have hh : exactCoefficientHomologyLinearMap F r S m ((coefficientCycleClass r S m).hom x) =
      (coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom z :=
    (exactCoefficientHomologyLinearMap_class F r S m x).trans
      (((coefficientCycleClass_eq_iff (r.map F) (S.map (exactCoefficientFunctor F)) m z _).mpr
        hx).symm)
  rw [jointExactHomologySecondaryClass_of_lift F G r S m _ hp
    ((coefficientCycleClass r S m).hom x) hh]
  rw [exactCoefficientHomologyLinearMap_class, map_sub]

/-- **Secondary zero on actual primary-zero target cycle classes is one shared
original cycle lift.**
For coefficient ring `A`, actual `F,G,r,S,m,z,z'`, primary zero earns a local
left lift; its actual secondary correction gives one source cycle for both target boundary classes.

Source: actual local secondary formula, original correction criterion, and source cycle addition.
-/
theorem jointExactHomologySecondaryClass_cycle_zero_iff
    (z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m)
    (z' : coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m)
    (hp : jointExactHomologyPrimaryProjection F G r S m (Submodule.Quotient.mk
      ((coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom z,
        (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom z')) = 0) :
    jointExactHomologySecondaryClass F G r S m
      (jointExactHomologyPrimaryKernelClass F G r S m
        ((coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom z,
          (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom z') hp) = 0 ↔
      ∃ x : coefficientCycles r S m,
        z - exactCoefficientCycleLinearMap F r S m x ∈
            coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m ∧
          z' - exactCoefficientCycleLinearMap G r S m x ∈
            coefficientBoundaries (r.map G) (S.map (exactCoefficientFunctor G)) m := by
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := (jointExactHomologyPrimaryProjection_cycle_zero_iff F G r S m z z').mp hp
    rw [jointExactHomologySecondaryClass_cycle_formula F G r S m z z' hp x hx] at hs
    obtain ⟨y, hy, hy'⟩ := (jointExactHomologyResidualCycleClass_zero_iff F G r S m z' x).mp hs
    exact ⟨x + y, jointExactHomologyCommonCycle_of_correction F G r S m z z' x y hx hy hy'⟩
  · rintro ⟨x, hx, hx'⟩
    apply (jointExactHomologySecondaryClass_local_zero_iff F G r S m _ hp).mpr
    refine ⟨(coefficientCycleClass r S m).hom x, ?_, ?_⟩
    · exact (exactCoefficientHomologyLinearMap_class F r S m x).trans
        (((coefficientCycleClass_eq_iff (r.map F) (S.map (exactCoefficientFunctor F)) m z _).mpr
          hx).symm)
    · exact (exactCoefficientHomologyLinearMap_class G r S m x).trans
        (((coefficientCycleClass_eq_iff (r.map G) (S.map (exactCoefficientFunctor G)) m z' _).mpr
          hx').symm)

/-- **Absence of a local original left cycle lift gives a nonzero primary class.**
For coefficient ring `A`, actual `F,G,r,S,m,z,z'`, every original source cycle
fails the actual left boundary lift, so the original joint class has nonzero primary projection.

Source: earned primary original-cycle zero criterion.
-/
theorem jointExactHomologyPrimaryProjection_nonzero_of_no_cycle_lift
    (z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m)
    (z' : coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m)
    (hn : ∀ x : coefficientCycles r S m,
      z - exactCoefficientCycleLinearMap F r S m x ∉
        coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m) :
    jointExactHomologyPrimaryProjection F G r S m (Submodule.Quotient.mk
      ((coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom z,
        (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom z')) ≠ 0 := by
  intro hp
  obtain ⟨x, hx⟩ := (jointExactHomologyPrimaryProjection_cycle_zero_iff F G r S m z z').mp hp
  exact hn x hx

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
