/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualImage

/-!
# Earned right-coordinate surjectivity from original left cycle lifts

A lift of the left target coordinate gives a representative of the actual
joint cokernel by subtracting its one joint source image. The original target
cycle-lifting condition earns left homology surjectivity, hence surjectivity of
the right-coordinate class map. No linear section or joint comparison outcome
is supplied as a premise.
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

/-- **An actual left-coordinate lift gives the right residual representative of a joint class.**
For coefficient ring `A`, actual `F,G,r,S,m,p,h`, the hypothesis `F_H(h)=p.1`
gives `[(0,p.2-G_H(h))]=[p]` in the actual original joint homology-image quotient.

Source: one actual joint source image, native linear subtraction, and quotient projection.
-/
theorem jointExactHomologyRightClassMap_of_lift
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)))
    (h : (coefficientHomologyFunctor r m).obj S)
    (hh : exactCoefficientHomologyLinearMap F r S m h = p.1) :
    jointExactHomologyRightClassMap F G r S m
      (p.2 - exactCoefficientHomologyLinearMap G r S m h) =
        (jointExactHomologyLinearMap F G r S m).range.mkQ p := by
  have hz : (jointExactHomologyLinearMap F G r S m).range.mkQ
      (jointExactHomologyLinearMap F G r S m h) = 0 :=
    Submodule.Quotient.mk_eq_zero.mpr ⟨h, rfl⟩
  have hp : (0, p.2 - exactCoefficientHomologyLinearMap G r S m h) =
      p - jointExactHomologyLinearMap F G r S m h := by
    apply Prod.ext
    · change (0 : (coefficientHomologyFunctor (r.map F) m).obj
        (S.map (exactCoefficientFunctor F))) = p.1 - exactCoefficientHomologyLinearMap F r S m h
      rw [hh, sub_self]
    · rfl
  calc
    jointExactHomologyRightClassMap F G r S m
        (p.2 - exactCoefficientHomologyLinearMap G r S m h) =
      (jointExactHomologyLinearMap F G r S m).range.mkQ
        (0, p.2 - exactCoefficientHomologyLinearMap G r S m h) := rfl
    _ = (jointExactHomologyLinearMap F G r S m).range.mkQ
        (p - jointExactHomologyLinearMap F G r S m h) := congrArg _ hp
    _ = (jointExactHomologyLinearMap F G r S m).range.mkQ p -
        (jointExactHomologyLinearMap F G r S m).range.mkQ
          (jointExactHomologyLinearMap F G r S m h) := map_sub _ _ _
    _ = (jointExactHomologyLinearMap F G r S m).range.mkQ p := by rw [hz, sub_zero]

variable (hlift : ∀ z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m,
  ∃ x : coefficientCycles r S m,
    z - exactCoefficientCycleLinearMap F r S m x ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m)

include hlift

/-- **Original left target-cycle lifts earn actual left homology surjectivity.**
For coefficient ring `A`, actual `F:C→D`, native `r:X ⊂ Y`, and original `S,m`,
each left target cycle lifts modulo its actual boundary module by the displayed `hlift`.

Source: the earned original exact homology cycle-lifting criterion.
-/
theorem jointExactHomologyLeftMap_surjective :
    Function.Surjective (exactCoefficientHomologyLinearMap F r S m) :=
  (exactCoefficientHomologyLinearMap_surjective_iff F r S m).mpr hlift

/-- **Original left target-cycle lifts make the actual right class map surjective.**
For coefficient ring `A`, actual `F,G,r,S,m` and the displayed original left
cycle lifts, each joint cokernel class has a right-coordinate representative after one source lift.

Source: earned actual left homology surjectivity and the original residual representative formula.
-/
theorem jointExactHomologyRightClassMap_surjective :
    Function.Surjective (jointExactHomologyRightClassMap F G r S m) := by
  intro q
  obtain ⟨p, hp⟩ := (jointExactHomologyLinearMap F G r S m).range.mkQ_surjective q
  obtain ⟨h, hh⟩ := jointExactHomologyLeftMap_surjective F r S m hlift p.1
  exact ⟨p.2 - exactCoefficientHomologyLinearMap G r S m h,
    (jointExactHomologyRightClassMap_of_lift F G r S m p h hh).trans hp⟩

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
