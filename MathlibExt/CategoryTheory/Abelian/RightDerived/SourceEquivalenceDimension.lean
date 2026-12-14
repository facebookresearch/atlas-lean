/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import MathlibExt.CategoryTheory.FunctorFamily.EssentiallySurjectivePrecomposition
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Precomposition
public import MathlibExt.CategoryTheory.Abelian.RightDerived.FaithfulExactTargetDimension

/-!
# Ordinary right-derived dimension under source equivalences

An additive equivalence `U : A ⥤ C` preserves injective objects and is exact. The
canonical mapped-resolution comparison identifies `Rⁿ(U ⋙ F)` with `U ⋙ RⁿF` for
every additive `F : C ⥤ D`. This comparison is natural in coefficient transformations
and preserves the original degree-zero units. Essential surjectivity then preserves
support and cohomological dimension, and exact faithful target functors can be applied
to the same derived objects without changing those bounds.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uA vA uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasInjectiveResolutions A]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (U : A ⥤ C) [U.Additive] [U.IsEquivalence] (F : C ⥤ D) [F.Additive]

private theorem precompHomologyIso_hom_id (n : ℕ) {X : A} (I : InjectiveResolution X) :
    (U.rightDerivedPrecompHomologyIso F n I).hom = 𝟙 _ := by
  let H := HomologicalComplex.homologyFunctor D (.up ℕ) n
  change H.map (((Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ F))
    (.up ℕ)).app I.cocomplex).inv) = 𝟙 _
  have h : (((Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ F))
      (.up ℕ)).app I.cocomplex).inv) = 𝟙 _ := by
    ext i
    rfl
  rw [h, Functor.map_id]

/-- For an additive source equivalence, the canonical comparison commutes in
every degree with any natural transformation of additive coefficient functors. -/
@[reassoc]
theorem rightDerivedPrecompIso_naturality_coefficients_app
    (F' : C ⥤ D) [F'.Additive] (α : F ⟶ F') (n : ℕ) (X : A) :
    (NatTrans.rightDerived (whiskerLeft U α) n).app X ≫
        (U.rightDerivedPrecompIso F' n).hom.app X =
      (U.rightDerivedPrecompIso F n).hom.app X ≫
        (NatTrans.rightDerived α n).app (U.obj X) := by
  let I := injectiveResolution X
  let J := U.mapInjectiveResolution I
  have hα : (NatTrans.mapHomologicalComplex (whiskerLeft U α) (.up ℕ)).app I.cocomplex =
      (NatTrans.mapHomologicalComplex α (.up ℕ)).app J.cocomplex := by
    ext i
    rfl
  rw [U.rightDerivedPrecompIso_hom_app_eq F' n I,
    U.rightDerivedPrecompIso_hom_app_eq F n I]
  simp only [rightDerivedPrecompIsoWithResolution, Iso.trans_hom, Iso.symm_hom,
    precompHomologyIso_hom_id, Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Category.assoc,
    I.isoRightDerivedObj_hom_naturality_functor (whiskerLeft U α) n,
    Category.assoc, ← J.isoRightDerivedObj_inv_naturality_functor α n, hα]

/-- The canonical source-equivalence comparison is natural in the additive
coefficient functor as an equality of natural transformations. -/
@[reassoc]
theorem rightDerivedPrecompIso_naturality_coefficients
    (F' : C ⥤ D) [F'.Additive] (α : F ⟶ F') (n : ℕ) :
    NatTrans.rightDerived (whiskerLeft U α) n ≫ (U.rightDerivedPrecompIso F' n).hom =
      (U.rightDerivedPrecompIso F n).hom ≫ whiskerLeft U (NatTrans.rightDerived α n) := by
  ext X
  exact rightDerivedPrecompIso_naturality_coefficients_app U F F' α n X

/-- The canonical mapped-resolution comparison detects vanishing at every
object carried by the source equivalence. -/
theorem rightDerived_isZero_obj_precomposition_equivalence_iff (n : ℕ) (X : A) :
    IsZero (((U ⋙ F).rightDerived n).obj X) ↔
      IsZero ((F.rightDerived n).obj (U.obj X)) :=
  ((U.rightDerivedPrecompIso F n).app X).isZero_iff

/-- An additive source equivalence preserves the degrees admitting a nonzero
ordinary right-derived value. -/
theorem rightDerived_support_precomposition_equivalence :
    FunctorFamily.support (U ⋙ F).rightDerived = FunctorFamily.support F.rightDerived :=
  (FunctorFamily.support_natIso (fun n => U.rightDerivedPrecompIso F n)).trans
    (FunctorFamily.support_precomp F.rightDerived U)

/-- An additive source equivalence preserves and reflects vanishing of the
entire ordinary right-derived family. -/
theorem rightDerived_isZeroFamily_precomposition_equivalence_iff :
    FunctorFamily.IsZeroFamily (U ⋙ F).rightDerived ↔
      FunctorFamily.IsZeroFamily F.rightDerived :=
  (FunctorFamily.isZeroFamily_natIso_iff (fun n => U.rightDerivedPrecompIso F n)).trans
    (FunctorFamily.isZeroFamily_precomp_iff F.rightDerived U)

/-- Every uniform cohomological upper bound is preserved and reflected by an
additive source equivalence. -/
theorem rightDerived_vanishesAbove_precomposition_equivalence_iff (d : ℕ) :
    FunctorFamily.VanishesAbove (U ⋙ F).rightDerived d ↔
      FunctorFamily.VanishesAbove F.rightDerived d :=
  (FunctorFamily.vanishesAbove_natIso_iff (fun n => U.rightDerivedPrecompIso F n) d).trans
    (FunctorFamily.vanishesAbove_precomp_iff F.rightDerived U d)

/-- An additive source equivalence preserves the top nonzero degree together
with the vanishing in every higher degree. -/
theorem rightDerived_hasDimension_precomposition_equivalence_iff (d : ℕ) :
    FunctorFamily.HasDimension (U ⋙ F).rightDerived d ↔
      FunctorFamily.HasDimension F.rightDerived d :=
  (FunctorFamily.hasDimension_natIso_iff (fun n => U.rightDerivedPrecompIso F n) d).trans
    (FunctorFamily.hasDimension_precomp_iff F.rightDerived U d)

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Postcomposition and source precomposition carry the original degree-zero
unit to the image under `G` of the original unit of `F`, as natural transformations. -/
@[reassoc]
theorem toRightDerivedZero_pre_postcomposition :
    ((U ⋙ F) ⋙ G).toRightDerivedZero ≫ ((U ⋙ F).rightDerivedCompIso G 0).hom ≫
        whiskerRight (U.rightDerivedPrecompIso F 0).hom G =
      whiskerRight (whiskerLeft U F.toRightDerivedZero) G := by
  ext X
  change ((U ⋙ F) ⋙ G).toRightDerivedZero.app X ≫
      ((U ⋙ F).rightDerivedCompIso G 0).hom.app X ≫
        G.map ((U.rightDerivedPrecompIso F 0).hom.app X) =
      G.map (F.toRightDerivedZero.app (U.obj X))
  rw [← Category.assoc,
    toRightDerivedZero_comp_rightDerivedCompIso_hom_app (U ⋙ F) G X,
    ← G.map_comp, U.rightDerivedPrecompIso_toRightDerivedZero F X]

variable [G.Faithful]

/-- A cohomological upper bound can be tested after an additive source
equivalence and exact faithful target postcomposition. -/
theorem rightDerived_vanishesAbove_pre_postcomposition_iff (d : ℕ) :
    FunctorFamily.VanishesAbove ((U ⋙ F) ⋙ G).rightDerived d ↔
      FunctorFamily.VanishesAbove F.rightDerived d :=
  (rightDerived_vanishesAbove_postcomposition_iff (U ⋙ F) G d).trans
    (rightDerived_vanishesAbove_precomposition_equivalence_iff U F d)

/-- Exact faithful target postcomposition and an additive source equivalence
preserve the same top nonzero degree and higher vanishing. -/
theorem rightDerived_hasDimension_pre_postcomposition_iff (d : ℕ) :
    FunctorFamily.HasDimension ((U ⋙ F) ⋙ G).rightDerived d ↔
      FunctorFamily.HasDimension F.rightDerived d :=
  (rightDerived_hasDimension_postcomposition_iff (U ⋙ F) G d).trans
    (rightDerived_hasDimension_precomposition_equivalence_iff U F d)

end CategoryTheory.Functor
