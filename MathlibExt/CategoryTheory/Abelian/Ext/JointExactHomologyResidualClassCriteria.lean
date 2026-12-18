/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualEquiv

/-!
# Original class and common-source criteria for the residual obstruction

Different actual left lifts have the same right residual class. Under original
left target-cycle lifts, the earned obstruction is zero exactly on the original
joint homology image. On actual target cycle classes its formula is the class of
the right cycle difference, and zero is equivalent to one shared original cycle
lift modulo the two actual target boundary modules.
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

/-- **The actual residual class is independent of the original left lift.**
For coefficient ring `A`, actual `F,G,r,S,m,y,h,h'`, equal actual left images
give `[y-G_H(h)]=[y-G_H(h')]` modulo the right image of the original left kernel.

Source: actual same-left-image source difference and native residual quotient subtraction.
-/
theorem jointExactHomologyResidualClass_lift_independent
    (y : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)))
    (h h' : (coefficientHomologyFunctor r m).obj S)
    (hh : exactCoefficientHomologyLinearMap F r S m h =
      exactCoefficientHomologyLinearMap F r S m h') :
    (jointExactHomologyRightKernelImage F G r S m).mkQ
        (y - exactCoefficientHomologyLinearMap G r S m h) =
      (jointExactHomologyRightKernelImage F G r S m).mkQ
        (y - exactCoefficientHomologyLinearMap G r S m h') := by
  have hz : (jointExactHomologyRightKernelImage F G r S m).mkQ
      (exactCoefficientHomologyLinearMap G r S m h -
        exactCoefficientHomologyLinearMap G r S m h') = 0 :=
    Submodule.Quotient.mk_eq_zero.mpr
      (jointExactHomologyRightKernelImage_sub_mem F G r S m h h' hh)
  rw [map_sub] at hz
  rw [map_sub, map_sub, sub_eq_zero.mp hz]

variable (hlift : ∀ z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m,
  ∃ x : coefficientCycles r S m,
    z - exactCoefficientCycleLinearMap F r S m x ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m)

/-- **Residual obstruction zero is exactly an original common-source homology lift.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift,p`, zero means one source
homology vector has both actual target coordinates of `p`.

Source: earned residual chart injectivity and native actual joint image-quotient zero criterion.
-/
theorem jointExactHomologyLiftObstruction_zero_iff
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyLiftObstruction F G r S m hlift p = 0 ↔
      ∃ h : (coefficientHomologyFunctor r m).obj S,
        exactCoefficientHomologyLinearMap F r S m h = p.1 ∧
          exactCoefficientHomologyLinearMap G r S m h = p.2 := by
  have he : jointExactHomologyLiftObstruction F G r S m hlift p = 0 ↔
      (jointExactHomologyLinearMap F G r S m).range.mkQ p = 0 := by
    constructor
    · intro hz
      exact (jointExactHomologyResidualEquiv F G r S m hlift).symm.injective
        (hz.trans (map_zero (jointExactHomologyResidualEquiv F G r S m hlift).symm).symm)
    · intro hz
      change (jointExactHomologyResidualEquiv F G r S m hlift).symm
        ((jointExactHomologyLinearMap F G r S m).range.mkQ p) = 0
      rw [hz, map_zero]
  rw [he, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  · rintro ⟨h, hf, hg⟩
    exact ⟨h, Prod.ext hf hg⟩

/-- **The earned residual-obstruction kernel is the actual original joint homology image.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift`, the native submodule equality
uses the actual two-coordinate common-source witness of residual obstruction zero.

Source: the earned residual zero criterion and native actual joint range membership.
-/
theorem jointExactHomologyLiftObstruction_kernel :
    (jointExactHomologyLiftObstruction F G r S m hlift).ker =
      (jointExactHomologyLinearMap F G r S m).range := by
  apply Submodule.ext
  intro p
  rw [jointExactHomologyLiftObstruction_zero_iff]
  constructor
  · rintro ⟨h, hf, hg⟩
    exact ⟨h, Prod.ext hf hg⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, congrArg Prod.fst hh, congrArg Prod.snd hh⟩

/-- **An original left cycle lift computes the residual obstruction of two target classes.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift,z,z',x`, the actual left
boundary condition gives the residual class of `z'-G_Z(x)` in the right homology quotient.

Source: original target cycle-class equality and the earned arbitrary-left-lift formula.
-/
theorem jointExactHomologyLiftObstruction_cycle_formula
    (z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m)
    (z' : coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m)
    (x : coefficientCycles r S m)
    (hx : z - exactCoefficientCycleLinearMap F r S m x ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m) :
    jointExactHomologyLiftObstruction F G r S m hlift
      ((coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom z,
        (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom z') =
      (jointExactHomologyRightKernelImage F G r S m).mkQ
        ((coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom
          (z' - exactCoefficientCycleLinearMap G r S m x)) := by
  have hh : exactCoefficientHomologyLinearMap F r S m
      ((coefficientCycleClass r S m).hom x) =
        (coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom z :=
    (exactCoefficientHomologyLinearMap_class F r S m x).trans
      (((coefficientCycleClass_eq_iff (r.map F) (S.map (exactCoefficientFunctor F)) m z _).mpr
        hx).symm)
  rw [jointExactHomologyLiftObstruction_of_lift F G r S m hlift _
    ((coefficientCycleClass r S m).hom x) hh]
  rw [exactCoefficientHomologyLinearMap_class, map_sub]

/-- **Residual obstruction zero on target classes is one original common-source cycle lift.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift,z,z'`, zero means a single
source cycle leaves actual boundary differences in both independent target worlds.

Source: actual residual common-source homology criterion and original source cycle representatives.
-/
theorem jointExactHomologyLiftObstruction_cycle_zero_iff
    (z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m)
    (z' : coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) :
    jointExactHomologyLiftObstruction F G r S m hlift
      ((coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom z,
        (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom z') = 0 ↔
      ∃ x : coefficientCycles r S m,
        z - exactCoefficientCycleLinearMap F r S m x ∈
            coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m ∧
          z' - exactCoefficientCycleLinearMap G r S m x ∈
            coefficientBoundaries (r.map G) (S.map (exactCoefficientFunctor G)) m := by
  rw [jointExactHomologyLiftObstruction_zero_iff]
  constructor
  · rintro ⟨h, hf, hg⟩
    obtain ⟨x, hx⟩ := coefficientCycleClass_surjective r S m h
    refine ⟨x, ?_, ?_⟩
    · apply (coefficientCycleClass_eq_iff (r.map F) (S.map (exactCoefficientFunctor F)) m z _).mp
      exact hf.symm.trans ((congrArg (exactCoefficientHomologyLinearMap F r S m) hx).symm.trans
        (exactCoefficientHomologyLinearMap_class F r S m x))
    · apply (coefficientCycleClass_eq_iff (r.map G) (S.map (exactCoefficientFunctor G)) m z' _).mp
      exact hg.symm.trans ((congrArg (exactCoefficientHomologyLinearMap G r S m) hx).symm.trans
        (exactCoefficientHomologyLinearMap_class G r S m x))
  · rintro ⟨x, hx, hx'⟩
    refine ⟨(coefficientCycleClass r S m).hom x, ?_, ?_⟩
    · exact (exactCoefficientHomologyLinearMap_class F r S m x).trans
        (((coefficientCycleClass_eq_iff (r.map F) (S.map (exactCoefficientFunctor F)) m z _).mpr
          hx).symm)
    · exact (exactCoefficientHomologyLinearMap_class G r S m x).trans
        (((coefficientCycleClass_eq_iff (r.map G) (S.map (exactCoefficientFunctor G)) m z' _).mpr
          hx').symm)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
