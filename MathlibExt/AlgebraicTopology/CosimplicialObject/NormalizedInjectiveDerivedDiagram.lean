/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.NormalizedInjectiveComparison
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Right-derived diagrams computed by normalized coaugmented cosimplicial objects

In an abelian category with injective resolutions, a diagram P of coaugmented cosimplicial
objects supplies its actual normalized injective resolutions from raw injectivity and
pointwise extra codegeneracies after a conservative homology-preserving functor F.

For any additive H, these normalized cochain maps assemble a cohomology diagram computing
H.rightDerived on the point diagram. H is not assumed to preserve homology. Reindexing,
natural transformations of H and maps of augmented diagrams commute with the native
comparison. The independently chosen extra codegeneracies need not commute with those maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicTopology

universe uJ vJ uK vK uC vC uD vD uE vE

namespace AlgebraicTopology.NormalizedInjectiveDerivedDiagram

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- The actual normalized cochain diagram, mapped by H and then passed to cohomology. -/
def cohomologyDiagram (P : J ⥤ CosimplicialObject.Augmented C) (H : C ⥤ E) [H.Additive]
    (n : ℕ) : J ⥤ E :=
  P ⋙ CosimplicialObject.Augmented.drop ⋙ normalizedCofaceMapComplex C ⋙
    H.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n

variable [HasInjectiveResolutions C]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
  (P : J ⥤ CosimplicialObject.Augmented C)
  (hP : ∀ j : J, ∀ n : ℕ, Injective ((P.obj j).right.obj (SimplexCategory.mk n)))
  (ed : ∀ j : J, NormalizedCoaugmentation.MappedExtraCodegeneracy F (P.obj j))

/-- Native injective-resolution comparisons assemble over an arbitrary index category.
Their naturality uses the original coaugmentation square, not compatibility of the chosen
extra codegeneracies with index maps. -/
def rightDerivedIso (H : C ⥤ E) [H.Additive] (n : ℕ) :
    P ⋙ CosimplicialObject.Augmented.point ⋙ H.rightDerived n ≅ cohomologyDiagram P H n :=
  NatIso.ofComponents
    (fun j => (CosimplicialObject.Augmented.normalizedInjectiveResolution
      F (P.obj j) (hP j) (ed j)).isoRightDerivedObj H n)
    (fun {i j} f => InjectiveResolution.isoRightDerivedObj_hom_naturality
      (P.map f).left
      (CosimplicialObject.Augmented.normalizedInjectiveResolution
        F (P.obj i) (hP i) (ed i))
      (CosimplicialObject.Augmented.normalizedInjectiveResolution
        F (P.obj j) (hP j) (ed j))
      ((normalizedCofaceMapComplex C).map (P.map f).right)
      (NormalizedCoaugmentation.naturality_zero (P.map f)) H n)

/-- The component keeps the native orientation from the right-derived object to the
cohomology of the actual H-mapped normalized complex. -/
@[simp]
theorem rightDerivedIso_hom_app (H : C ⥤ E) [H.Additive] (n : ℕ) (j : J) :
    (rightDerivedIso F P hP ed H n).hom.app j =
      ((CosimplicialObject.Augmented.normalizedInjectiveResolution
        F (P.obj j) (hP j) (ed j)).isoRightDerivedObj H n).hom := rfl

/-- The inverse uses the reverse native comparison on the same complex. -/
@[simp]
theorem rightDerivedIso_inv_app (H : C ⥤ E) [H.Additive] (n : ℕ) (j : J) :
    (rightDerivedIso F P hP ed H n).inv.app j =
      ((CosimplicialObject.Augmented.normalizedInjectiveResolution
        F (P.obj j) (hP j) (ed j)).isoRightDerivedObj H n).inv := rfl

/-- Reindexing carries the given raw injectivity and codegeneracy data pointwise. -/
@[simp]
theorem rightDerivedIso_precomp {K : Type uK} [Category.{vK} K] (T : K ⥤ J)
    (H : C ⥤ E) [H.Additive] (n : ℕ) :
    rightDerivedIso F (T ⋙ P) (fun k => hP (T.obj k)) (fun k => ed (T.obj k)) H n =
      Functor.isoWhiskerLeft T (rightDerivedIso F P hP ed H n) := rfl

/-- A natural transformation of additive coefficient functors commutes with the derived
comparison through its actual degreewise complex map. No coefficient exactness is assumed. -/
theorem rightDerivedIso_coefficient_naturality {H H' : C ⥤ E} [H.Additive] [H'.Additive]
    (α : H ⟶ H') (n : ℕ) :
    Functor.whiskerLeft (P ⋙ CosimplicialObject.Augmented.point) (NatTrans.rightDerived α n) ≫
        (rightDerivedIso F P hP ed H' n).hom =
      (rightDerivedIso F P hP ed H n).hom ≫
        Functor.whiskerLeft
          (P ⋙ CosimplicialObject.Augmented.drop ⋙ normalizedCofaceMapComplex C)
          (Functor.whiskerRight (α.mapHomologicalComplex (ComplexShape.up ℕ))
            (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n)) := by
  ext j
  let I := CosimplicialObject.Augmented.normalizedInjectiveResolution
    F (P.obj j) (hP j) (ed j)
  change (NatTrans.rightDerived α n).app (P.obj j).left ≫ (I.isoRightDerivedObj H' n).hom =
    (I.isoRightDerivedObj H n).hom ≫
      (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).map
        ((α.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex)
  rw [InjectiveResolution.rightDerived_app_eq α I n]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A natural map of augmented cosimplicial diagrams commutes with the comparison. Both
families of codegeneracies can be chosen without natural compatibility. -/
theorem rightDerivedIso_diagram_naturality
    {Q : J ⥤ CosimplicialObject.Augmented C} (η : P ⟶ Q)
    (hQ : ∀ j : J, ∀ n : ℕ, Injective ((Q.obj j).right.obj (SimplexCategory.mk n)))
    (edQ : ∀ j : J, NormalizedCoaugmentation.MappedExtraCodegeneracy F (Q.obj j))
    (H : C ⥤ E) [H.Additive] (n : ℕ) :
    Functor.whiskerRight (Functor.whiskerRight η CosimplicialObject.Augmented.point)
        (H.rightDerived n) ≫ (rightDerivedIso F Q hQ edQ H n).hom =
      (rightDerivedIso F P hP ed H n).hom ≫
        Functor.whiskerRight
          (Functor.whiskerRight (Functor.whiskerRight η CosimplicialObject.Augmented.drop)
            (normalizedCofaceMapComplex C))
          (H.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
            HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n) := by
  ext j
  exact InjectiveResolution.isoRightDerivedObj_hom_naturality
    (η.app j).left
    (CosimplicialObject.Augmented.normalizedInjectiveResolution
      F (P.obj j) (hP j) (ed j))
    (CosimplicialObject.Augmented.normalizedInjectiveResolution
      F (Q.obj j) (hQ j) (edQ j))
    ((normalizedCofaceMapComplex C).map (η.app j).right)
    (NormalizedCoaugmentation.naturality_zero (η.app j)) H n

end AlgebraicTopology.NormalizedInjectiveDerivedDiagram

end
