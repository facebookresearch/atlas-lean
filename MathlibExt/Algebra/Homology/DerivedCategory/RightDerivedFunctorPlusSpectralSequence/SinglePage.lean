/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence.E2

/-!
# The single-object presentation of the second right-derived page

The length-one truncation interval is the single object on the corresponding
cohomology object. The canonical shift comparison identifies its degree
p + q derived cohomology with degree p of that object placed in degree
zero. This gives a natural presentation of the existing second page before
choosing an ordinary right-derived comparison for the degree p.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC uD vD wD

open CategoryTheory

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The canonical length-one interval and shift comparisons, before any
ordinary right-derived singleton normalization is applied. -/
def rightDerivedFunctorPlusSpectralSequenceIntervalSingleIso (p q : ℤ) :
    DerivedCategory.Plus.TStructure.t.truncGELT q (q + 1) ⋙
        F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (p + q) ≅
      DerivedCategory.Plus.homologyFunctor C q ⋙
        (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
          DerivedCategory.Plus.homologyFunctor D p) :=
  isoWhiskerRight (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor q)
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (p + q)) ≪≫
    associator _ _ _ ≪≫
      isoWhiskerLeft (DerivedCategory.Plus.homologyFunctor C q)
        (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso F.rightDerivedFunctorPlus p q)

/-- The interval-to-single comparison has the actual truncated-singleton map
followed by the canonical degree-shift comparison as its forward morphism. -/
@[simp]
theorem rightDerivedFunctorPlusSpectralSequenceIntervalSingleIso_hom_app
    (K : DerivedCategory.Plus C) (p q : ℤ) :
    (F.rightDerivedFunctorPlusSpectralSequenceIntervalSingleIso p q).hom.app K =
      (DerivedCategory.Plus.homologyFunctor D (p + q)).map
          (F.rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor q).hom.app K) ≫
        (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
          F.rightDerivedFunctorPlus p q).hom.app
            ((DerivedCategory.Plus.homologyFunctor C q).obj K) := by
  simp [rightDerivedFunctorPlusSpectralSequenceIntervalSingleIso, Category.assoc]

/-- The same second-page object identified with derived cohomology of its
single cohomology object placed in degree zero. -/
def rightDerivedFunctorPlusSpectralSequenceE2SingleIso
    (K : DerivedCategory.Plus C) (p q : ℤ) :
    ((F.rightDerivedFunctorPlusSpectralSequence K).page 2 le_rfl).X (p, q) ≅
      (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D p).obj
          ((DerivedCategory.Plus.homologyFunctor C q).obj K) :=
  F.rightDerivedFunctorPlusSpectralSequenceE2IntervalIso K p q ≪≫
    (F.rightDerivedFunctorPlusSpectralSequenceIntervalSingleIso p q).app K

/-- The single-object presentation preserves the existing native page map
and the original cohomology-object map. -/
@[reassoc]
theorem rightDerivedFunctorPlusSpectralSequenceE2SingleIso_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (p q : ℤ) :
    (F.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f (p, q) ≫
        (F.rightDerivedFunctorPlusSpectralSequenceE2SingleIso L p q).hom =
      (F.rightDerivedFunctorPlusSpectralSequenceE2SingleIso K p q).hom ≫
        (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
          DerivedCategory.Plus.homologyFunctor D p).map
            ((DerivedCategory.Plus.homologyFunctor C q).map f) := by
  dsimp only [rightDerivedFunctorPlusSpectralSequenceE2SingleIso, Iso.trans_hom]
  rw [← Category.assoc, F.rightDerivedFunctorPlusSpectralSequenceE2IntervalIso_naturality f p q,
    Category.assoc,
    (F.rightDerivedFunctorPlusSpectralSequenceIntervalSingleIso p q).hom.naturality f,
    ← Category.assoc]

end CategoryTheory.Functor
