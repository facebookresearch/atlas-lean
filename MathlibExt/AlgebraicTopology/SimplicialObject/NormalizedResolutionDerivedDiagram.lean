/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedProjectiveResolution
public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Derived functors computed by normalized simplicial diagrams

Let C be an abelian category with projective resolutions and P a diagram of augmented
simplicial objects in C. Its raw terms are projective. After an additive, conservative,
homology-preserving functor F, each augmented object has an extra degeneracy. These data
supply the normalized projective resolutions of the augmentation points.

For any additive coefficient functor H, their actual normalized chain maps assemble the
homology of H applied to those resolutions into a diagram naturally isomorphic to the
left-derived functor of H on the point diagram. H need not preserve homology. The comparison
commutes with reindexing, maps of augmented diagrams, and natural transformations of H.
The chosen extra degeneracies need not commute with those maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

universe uJ vJ uK vK uC vC uD vD uE vE

namespace AlgebraicTopology.NormalizedResolutionDerivedDiagram

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- The homology diagram uses the literal Moore maps of the augmented simplicial diagram,
followed by the additive coefficient functor. No exactness of H is required. -/
def homologyDiagram (P : J ⥤ SimplicialObject.Augmented C) (H : C ⥤ E) [H.Additive]
    (n : ℕ) : J ⥤ E :=
  P ⋙ SimplicialObject.Augmented.drop ⋙ normalizedMooreComplex C ⋙
    H.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
      HomologicalComplex.homologyFunctor E (ComplexShape.down ℕ) n

/-- The degree-zero components of the normalized augmentation satisfy the point-map
comparison for every augmented morphism in an abelian category. -/
theorem augmentation_map_zero {P Q : SimplicialObject.Augmented C} (f : P ⟶ Q) :
    ((normalizedMooreComplex C).map f.left).f 0 ≫
        (NormalizedAugmentation.augmentation Q).f 0 =
      (NormalizedAugmentation.augmentation P).f 0 ≫ f.right := by
  have h := congrArg
    (fun g : NormalizedAugmentation.complex P ⟶ (ChainComplex.single₀ C).obj Q.right => g.f 0)
    (NormalizedAugmentation.augmentation_naturality f)
  dsimp only [NormalizedAugmentation.complex] at h
  simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using! h

variable [HasProjectiveResolutions C]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
  (P : J ⥤ SimplicialObject.Augmented C)
  (hP : ∀ j : J, ∀ n : ℕ,
    Projective ((P.obj j).left.obj (op (SimplexCategory.mk n))))

/-- A native left extra degeneracy after F, chosen separately at each index, computes the
left-derived functor of any additive H by the normalized diagram. Naturality follows from
the actual augmentation square and native projective-resolution comparison. -/
def leftDerivedIso
    (ed : ∀ j : J, SimplicialObject.Augmented.ExtraDegeneracy
      (NormalizedAugmentation.mapped F (P.obj j)))
    (H : C ⥤ E) [H.Additive] (n : ℕ) :
    P ⋙ SimplicialObject.Augmented.point ⋙ H.leftDerived n ≅ homologyDiagram P H n :=
  NatIso.ofComponents
    (fun j => (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      F (P.obj j) (hP j) (ed j)).isoLeftDerivedObj H n)
    (fun {i j} f => ProjectiveResolution.isoLeftDerivedObj_hom_naturality
      (P.map f).right
      (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
        F (P.obj i) (hP i) (ed i))
      (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
        F (P.obj j) (hP j) (ed j))
      ((normalizedMooreComplex C).map (P.map f).left)
      (augmentation_map_zero (P.map f)) H n)

/-- Terminal-face right extra degeneracies give the same diagram-level computation. They
are required only after F, while raw projectivity is required in C. -/
def leftDerivedIsoOfRightExtraDegeneracy
    (ed : ∀ j : J, SimplicialObject.Augmented.RightExtraDegeneracy
      (NormalizedAugmentation.mapped F (P.obj j)))
    (H : C ⥤ E) [H.Additive] (n : ℕ) :
    P ⋙ SimplicialObject.Augmented.point ⋙ H.leftDerived n ≅ homologyDiagram P H n :=
  NatIso.ofComponents
    (fun j => (SimplicialObject.Augmented.normalizedProjectiveResolution
      F (P.obj j) (hP j) (ed j)).isoLeftDerivedObj H n)
    (fun {i j} f => ProjectiveResolution.isoLeftDerivedObj_hom_naturality
      (P.map f).right
      (SimplicialObject.Augmented.normalizedProjectiveResolution
        F (P.obj i) (hP i) (ed i))
      (SimplicialObject.Augmented.normalizedProjectiveResolution
        F (P.obj j) (hP j) (ed j))
      ((normalizedMooreComplex C).map (P.map f).left)
      (augmentation_map_zero (P.map f)) H n)

variable
  (ed : ∀ j : J, SimplicialObject.Augmented.ExtraDegeneracy
    (NormalizedAugmentation.mapped F (P.obj j)))

/-- The comparison component is the native chosen-resolution computation, retaining its
orientation from the left-derived object to the actual normalized homology. -/
@[simp]
theorem leftDerivedIso_hom_app (H : C ⥤ E) [H.Additive] (n : ℕ) (j : J) :
    (leftDerivedIso F P hP ed H n).hom.app j =
      ((SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
        F (P.obj j) (hP j) (ed j)).isoLeftDerivedObj H n).hom := rfl

/-- Its inverse has the native comparison's reverse direction. -/
@[simp]
theorem leftDerivedIso_inv_app (H : C ⥤ E) [H.Additive] (n : ℕ) (j : J) :
    (leftDerivedIso F P hP ed H n).inv.app j =
      ((SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
        F (P.obj j) (hP j) (ed j)).isoLeftDerivedObj H n).inv := rfl

/-- Reindexing pulls back both raw projectivity and the chosen extra degeneracies. The
comparison is the whiskering of the original natural isomorphism. -/
@[simp]
theorem leftDerivedIso_precomp {K : Type uK} [Category.{vK} K] (T : K ⥤ J)
    (H : C ⥤ E) [H.Additive] (n : ℕ) :
    leftDerivedIso F (T ⋙ P) (fun k => hP (T.obj k)) (fun k => ed (T.obj k)) H n =
      Functor.isoWhiskerLeft T (leftDerivedIso F P hP ed H n) := rfl

/-- A natural transformation of additive coefficient functors commutes with the normalized
comparison. The right-hand map is the actual degreewise transformation on the same complex;
neither coefficient functor is assumed exact. -/
theorem leftDerivedIso_coefficient_naturality {H H' : C ⥤ E} [H.Additive] [H'.Additive]
    (α : H ⟶ H') (n : ℕ) :
    Functor.whiskerLeft (P ⋙ SimplicialObject.Augmented.point) (NatTrans.leftDerived α n) ≫
        (leftDerivedIso F P hP ed H' n).hom =
      (leftDerivedIso F P hP ed H n).hom ≫
        Functor.whiskerLeft (P ⋙ SimplicialObject.Augmented.drop ⋙ normalizedMooreComplex C)
          (Functor.whiskerRight (α.mapHomologicalComplex (ComplexShape.down ℕ))
            (HomologicalComplex.homologyFunctor E (ComplexShape.down ℕ) n)) := by
  ext j
  let R := SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
    F (P.obj j) (hP j) (ed j)
  change (NatTrans.leftDerived α n).app (P.obj j).right ≫ (R.isoLeftDerivedObj H' n).hom =
    (R.isoLeftDerivedObj H n).hom ≫
      (HomologicalComplex.homologyFunctor E (ComplexShape.down ℕ) n).map
        ((α.mapHomologicalComplex (ComplexShape.down ℕ)).app R.complex)
  rw [ProjectiveResolution.leftDerived_app_eq α R n]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A map of augmented diagrams commutes with the derived computation through its actual
point and Moore maps. Its extra degeneracies may be chosen independently of the source. -/
theorem leftDerivedIso_diagram_naturality
    {Q : J ⥤ SimplicialObject.Augmented C} (η : P ⟶ Q)
    (hQ : ∀ j : J, ∀ n : ℕ,
      Projective ((Q.obj j).left.obj (op (SimplexCategory.mk n))))
    (edQ : ∀ j : J, SimplicialObject.Augmented.ExtraDegeneracy
      (NormalizedAugmentation.mapped F (Q.obj j)))
    (H : C ⥤ E) [H.Additive] (n : ℕ) :
    Functor.whiskerRight (Functor.whiskerRight η SimplicialObject.Augmented.point)
        (H.leftDerived n) ≫ (leftDerivedIso F Q hQ edQ H n).hom =
      (leftDerivedIso F P hP ed H n).hom ≫
        Functor.whiskerRight
          (Functor.whiskerRight (Functor.whiskerRight η SimplicialObject.Augmented.drop)
            (normalizedMooreComplex C))
          (H.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
            HomologicalComplex.homologyFunctor E (ComplexShape.down ℕ) n) := by
  ext j
  exact ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (η.app j).right
    (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      F (P.obj j) (hP j) (ed j))
    (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      F (Q.obj j) (hQ j) (edQ j))
    ((normalizedMooreComplex C).map (η.app j).left)
    (augmentation_map_zero (η.app j)) H n

end AlgebraicTopology.NormalizedResolutionDerivedDiagram

end
