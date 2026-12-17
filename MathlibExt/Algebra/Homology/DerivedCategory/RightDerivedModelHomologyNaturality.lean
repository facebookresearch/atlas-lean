/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedKInjectiveModel

/-!
# Original right-derived model homology naturality

The native plus quotient and native derived homology factorization
give the homology comparison on bounded complexes. The existing
model homology Iso retains that same factorization. Its naturality
therefore follows from the original model square and the native
homology-factorization square, without preservation of homology
by the additive coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD wC wD

namespace DerivedCategory.Plus

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]

/-- The existing native derived homology factors through the original plus quotient. -/
def homologyFunctorFactorsPlus (n : ℤ) :
    (DerivedCategory.Plus.Q (C := C)) ⋙ DerivedCategory.Plus.homologyFunctor C n ≅
      CochainComplex.Plus.ι C ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n :=
  (Functor.associator DerivedCategory.Plus.Q (DerivedCategory.Plus.ι C)
      (DerivedCategory.homologyFunctor C n)).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso C)
      (DerivedCategory.homologyFunctor C n) ≪≫
    Functor.associator (CochainComplex.Plus.ι C) DerivedCategory.Q
      (DerivedCategory.homologyFunctor C n) ≪≫
    Functor.isoWhiskerLeft (CochainComplex.Plus.ι C)
      (DerivedCategory.homologyFunctorFactors C n)

end DerivedCategory.Plus

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive]

/-- The same original homology comparison retains the native plus factorization. -/
theorem rightDerivedFunctorPlusModelHomologyIso_hom
    (A I : CochainComplex.Plus C) [I.obj.IsKInjective]
    (α : A ⟶ I) (hα : CochainComplex.Plus.quasiIso C α) (n : ℤ) :
    (rightDerivedFunctorPlusModelHomologyIso F A I α hα n).hom =
      (DerivedCategory.Plus.homologyFunctor D n).map
          (rightDerivedFunctorPlusModelIso F A I α hα).hom ≫
        (DerivedCategory.Plus.homologyFunctorFactorsPlus n).hom.app
          (F.mapCochainComplexPlus.obj I) := by
  dsimp [rightDerivedFunctorPlusModelHomologyIso,
    DerivedCategory.Plus.homologyFunctorFactorsPlus]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]

/-- The actual compatible original maps give the same model homology square. -/
@[reassoc]
theorem rightDerivedFunctorPlusModelHomologyIso_naturality
    (A B I J : CochainComplex.Plus C) [I.obj.IsKInjective] [J.obj.IsKInjective]
    (α : A ⟶ I) (β : B ⟶ J)
    (hα : CochainComplex.Plus.quasiIso C α) (hβ : CochainComplex.Plus.quasiIso C β)
    (f : A ⟶ B) (g : I ⟶ J) (h : α ≫ g = f ≫ β) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f)) ≫
        (rightDerivedFunctorPlusModelHomologyIso F B J β hβ n).hom =
      (rightDerivedFunctorPlusModelHomologyIso F A I α hα n).hom ≫
        homologyMap ((F.mapCochainComplexPlus.map g).hom) n := by
  let H := DerivedCategory.Plus.homologyFunctor D n
  let η := DerivedCategory.Plus.homologyFunctorFactorsPlus (C := D) n
  have hm := congrArg H.map (rightDerivedFunctorPlusModelIso_naturality
    F A B I J α β hα hβ f g h)
  simp only [Functor.map_comp] at hm
  have hn := η.hom.naturality (F.mapCochainComplexPlus.map g)
  rw [rightDerivedFunctorPlusModelHomologyIso_hom,
    rightDerivedFunctorPlusModelHomologyIso_hom]
  change H.map (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f)) ≫
      (H.map (rightDerivedFunctorPlusModelIso F B J β hβ).hom ≫
        η.hom.app (F.mapCochainComplexPlus.obj J)) =
    (H.map (rightDerivedFunctorPlusModelIso F A I α hα).hom ≫
      η.hom.app (F.mapCochainComplexPlus.obj I)) ≫ _
  rw [← Category.assoc, hm, Category.assoc]
  simp only [Category.assoc]
  exact congrArg (fun k => H.map (rightDerivedFunctorPlusModelIso F A I α hα).hom ≫ k) hn

end CategoryTheory.Functor
