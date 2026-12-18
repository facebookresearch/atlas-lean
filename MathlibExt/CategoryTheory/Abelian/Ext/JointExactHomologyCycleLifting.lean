/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyTargetCycles

/-!
# Joint actual cycle lifting for exact homology comparisons

Native joint surjectivity is one original source cycle lifting both target
classes simultaneously. It does not follow from separate surjectivity of the
two comparisons. The criterion uses the original two target boundary differences
and actual source cycle representatives; no lifting outcome is supplied.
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

/-- **Joint actual exact homology surjectivity is simultaneous original cycle lifting.**
For original `F,G,S,r,m`, every target cycle pair `(z_D,z_E)` must have one
original source cycle `z` whose two actual images differ from that pair by
their original target boundaries.

Source: actual joint target classes and earned original source cycle representatives.
-/
theorem jointExactHomologyLinearMap_surjective_iff :
    Function.Surjective (jointExactHomologyLinearMap F G r S m) ↔
      ∀ z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m,
        ∀ z' : coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m,
          ∃ x : coefficientCycles r S m,
            (z - exactCoefficientCycleLinearMap F r S m x ∈
                coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m) ∧
              (z' - exactCoefficientCycleLinearMap G r S m x ∈
                coefficientBoundaries (r.map G) (S.map (exactCoefficientFunctor G)) m) := by
  constructor
  · intro hs z z'
    obtain ⟨h, hh⟩ := hs
      ((coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom z,
        (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom z')
    obtain ⟨x, hx⟩ := coefficientCycleClass_surjective r S m h
    refine ⟨x, ?_, ?_⟩
    · apply (coefficientCycleClass_eq_iff (r.map F) (S.map (exactCoefficientFunctor F)) m z _).mp
      have hf := congrArg Prod.fst hh
      exact hf.symm.trans ((congrArg (exactCoefficientHomologyLinearMap F r S m) hx).symm.trans
        (exactCoefficientHomologyLinearMap_class F r S m x))
    · apply (coefficientCycleClass_eq_iff (r.map G) (S.map (exactCoefficientFunctor G)) m z' _).mp
      have hg := congrArg Prod.snd hh
      exact hg.symm.trans ((congrArg (exactCoefficientHomologyLinearMap G r S m) hx).symm.trans
        (exactCoefficientHomologyLinearMap_class G r S m x))
  · intro hlift h
    obtain ⟨z, hz⟩ := coefficientCycleClass_surjective (r.map F)
      (S.map (exactCoefficientFunctor F)) m h.1
    obtain ⟨z', hz'⟩ := coefficientCycleClass_surjective (r.map G)
      (S.map (exactCoefficientFunctor G)) m h.2
    obtain ⟨x, hx, hx'⟩ := hlift z z'
    refine ⟨(coefficientCycleClass r S m).hom x, ?_⟩
    apply Prod.ext
    · exact (exactCoefficientHomologyLinearMap_class F r S m x).trans
        (((coefficientCycleClass_eq_iff (r.map F) (S.map (exactCoefficientFunctor F)) m z _).mpr
          hx).symm.trans hz)
    · exact (exactCoefficientHomologyLinearMap_class G r S m x).trans
        (((coefficientCycleClass_eq_iff (r.map G) (S.map (exactCoefficientFunctor G)) m z' _).mpr
          hx').symm.trans hz')

/-- **One actual exact homology comparison detecting source classes makes the joint map injective.**
For original `F,G,S,r,m`, if `F_H` is injective, the actual joint product map is
injective by its original first component. No property of `G_H` is assumed.

Source: the native actual product comparison and first-coordinate projection.
-/
theorem jointExactHomologyLinearMap_injective_of_left
    (hF : Function.Injective (exactCoefficientHomologyLinearMap F r S m)) :
    Function.Injective (jointExactHomologyLinearMap F G r S m) := by
  intro x y h
  exact hF (congrArg Prod.fst h)

/-- **An actual simultaneous cycle-boundary obstruction prevents joint exact homology injectivity.**
For original `F,G,S,r,m`, a source cycle outside the original source boundaries
whose two actual images are target boundaries gives a noninjective joint comparison.

Source: the earned simultaneous original cycle-boundary reflection criterion.
-/
theorem jointExactHomologyLinearMap_not_injective
    (z : coefficientCycles r S m) (hz : z ∉ coefficientBoundaries r S m)
    (hFz : exactCoefficientCycleLinearMap F r S m z ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m)
    (hGz : exactCoefficientCycleLinearMap G r S m z ∈
      coefficientBoundaries (r.map G) (S.map (exactCoefficientFunctor G)) m) :
    ¬ Function.Injective (jointExactHomologyLinearMap F G r S m) := by
  intro hi
  exact hz ((jointExactHomologyLinearMap_injective_iff F G r S m).mp hi z ⟨hFz, hGz⟩)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
