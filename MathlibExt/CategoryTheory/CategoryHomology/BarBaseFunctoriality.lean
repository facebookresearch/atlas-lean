/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.CategoryHomology.BarFunctoriality

/-!
# Base-category functoriality for coefficient bars

A functor `F : C ⥤ D` reindexes composable-arrow coproducts and gives a map
from the coefficient bar of `F ⋙ M` to the coefficient bar of `M`.
Identity coefficient morphisms on each summand make the degree maps compatible
with faces and degeneracies, hence with simplicial data, genuine simplicial
objects, and unnormalized alternating-face complexes.

Identity and composition are expressed using the canonical left unitor and
associator coefficient transformations. Coefficient transformations commute
with base reindexing, both degreewise and on the associated simplicial bars.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

namespace CategoryTheory.CategoryHomology

universe vC vD vE uC uD uE vA uA

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {E : Type uE} [Category.{vE} E]
variable {A : Type uA} [Category.{vA} A]
variable [HasCoproducts.{max uC vC} A]
variable [HasCoproducts.{max uD vD} A]

/-- Degreewise coefficient-bar map induced by reindexing composable arrows
along a functor. -/
noncomputable def coefficientBarBaseMap (F : C ⥤ D) (M : D ⥤ A) (n : ℕ) :
    coefficientBarObj (F ⋙ M) n ⟶ coefficientBarObj M n :=
  Sigma.map' (fun sigma => (F.mapComposableArrows n).obj sigma)
    (fun _ => 𝟙 _)

/-- Formula for category-bar base reindexing on one chain summand. -/
@[reassoc (attr := simp)]
theorem coefficientBarι_baseMap (F : C ⥤ D) (M : D ⥤ A)
    {n : ℕ} (sigma : ComposableArrows C n) :
    coefficientBarι (F ⋙ M) sigma ≫ coefficientBarBaseMap F M n =
      coefficientBarι M ((F.mapComposableArrows n).obj sigma) := by
  change Sigma.ι (coefficientBarFamily (F ⋙ M) n) sigma ≫
      Sigma.map' (f := coefficientBarFamily M n)
        (g := coefficientBarFamily (F ⋙ M) n)
        (fun tau => (F.mapComposableArrows n).obj tau)
        (fun _ => 𝟙 _) = _
  rw [Sigma.ι_comp_map', Category.id_comp]

omit [HasCoproducts.{max uC vC} A]
  [HasCoproducts.{max uD vD} A] in
private theorem coefficientFaceHom_baseMap (F : C ⥤ D) (M : D ⥤ A)
    {n : ℕ} (i : Fin (n + 2)) (sigma : ComposableArrows C (n + 1)) :
    coefficientFaceHom (F ⋙ M) i sigma =
      coefficientFaceHom M i ((F.mapComposableArrows (n + 1)).obj sigma) := by
  unfold coefficientFaceHom
  simp only [Functor.comp_map]
  unfold faceLeftHom
  rfl

omit [HasCoproducts.{max uC vC} A]
  [HasCoproducts.{max uD vD} A] in
private theorem coefficientDegeneracyHom_baseMap
    (F : C ⥤ D) (M : D ⥤ A) {n : ℕ}
    (i : Fin (n + 1)) (sigma : ComposableArrows C n) :
    coefficientDegeneracyHom (F ⋙ M) i sigma =
      coefficientDegeneracyHom M i ((F.mapComposableArrows n).obj sigma) := by
  unfold coefficientDegeneracyHom
  simp only [Functor.comp_map]
  unfold degeneracyLeftHom
  rfl

/-- Degreewise category-bar base maps commute with every face. -/
theorem coefficientBarBaseMap_naturality_face
    (F : C ⥤ D) (M : D ⥤ A) {n : ℕ} (i : Fin (n + 2)) :
    coefficientBarBaseMap F M (n + 1) ≫ coefficientBarFace M i =
      coefficientBarFace (F ⋙ M) i ≫ coefficientBarBaseMap F M n := by
  unfold coefficientBarBaseMap coefficientBarFace
  rw [Sigma.map'_comp_map', Sigma.map'_comp_map']
  apply Sigma.map'_eq rfl
  intro sigma
  simpa only [Category.id_comp, Category.comp_id, eqToHom_refl] using
    (coefficientFaceHom_baseMap F M i sigma).symm

/-- Degreewise category-bar base maps commute with every degeneracy. -/
theorem coefficientBarBaseMap_naturality_degeneracy
    (F : C ⥤ D) (M : D ⥤ A) {n : ℕ} (i : Fin (n + 1)) :
    coefficientBarBaseMap F M n ≫ coefficientBarDegeneracy M i =
      coefficientBarDegeneracy (F ⋙ M) i ≫
        coefficientBarBaseMap F M (n + 1) := by
  unfold coefficientBarBaseMap coefficientBarDegeneracy
  rw [Sigma.map'_comp_map', Sigma.map'_comp_map']
  apply Sigma.map'_eq rfl
  intro sigma
  simpa only [Category.id_comp, Category.comp_id, eqToHom_refl] using
    (coefficientDegeneracyHom_baseMap F M i sigma).symm

/-- Coefficient naturality commutes with reindexing the base category,
degreewise on coefficient bars. -/
theorem coefficientBarMap_baseMap_naturality
    (F : C ⥤ D) {M N : D ⥤ A} (alpha : M ⟶ N) (n : ℕ) :
    coefficientBarMap (Functor.whiskerLeft F alpha) n ≫
        coefficientBarBaseMap F N n =
      coefficientBarBaseMap F M n ≫ coefficientBarMap alpha n := by
  apply coefficientBar_hom_ext (F ⋙ M)
  intro sigma
  simp only [coefficientBarι_map_assoc, coefficientBarι_baseMap_assoc]
  rw [coefficientBarι_baseMap, coefficientBarι_map]
  rfl

omit [HasCoproducts.{max uD vD} A] in
/-- Base reindexing along the identity is the canonical left-unitor
coefficient map. -/
theorem coefficientBarBaseMap_id (M : C ⥤ A) (n : ℕ) :
    coefficientBarBaseMap (Functor.id C) M n =
      coefficientBarMap (Functor.leftUnitor M).hom n := by
  apply coefficientBar_hom_ext ((Functor.id C) ⋙ M)
  intro sigma
  rw [coefficientBarι_baseMap, coefficientBarι_map]
  have hsigma : ((Functor.id C).mapComposableArrows n).obj sigma = sigma :=
    Functor.comp_id sigma
  rw [Functor.leftUnitor_hom_app]
  have hi := CategoryTheory.eqToHom_naturality
    (fun tau => coefficientBarι M tau) hsigma
  have hobj : congrArg (coefficientBarFamily M n) hsigma = rfl :=
    Subsingleton.elim _ _
  have hi' : coefficientBarι M (((Functor.id C).mapComposableArrows n).obj sigma) =
      coefficientBarι M sigma := by
    simpa only [hobj, eqToHom_refl, Category.id_comp, Category.comp_id]
      using hi
  exact hi'.trans (Category.id_comp _).symm

/-- Reindexing along a composite is iterated reindexing after the canonical
associator coefficient map. -/
theorem coefficientBarBaseMap_comp
    [HasCoproducts.{max uE vE} A]
    (F : C ⥤ D) (G : D ⥤ E) (M : E ⥤ A) (n : ℕ) :
    coefficientBarBaseMap (F ⋙ G) M n =
      coefficientBarMap (Functor.associator F G M).hom n ≫
        coefficientBarBaseMap F (G ⋙ M) n ≫
          coefficientBarBaseMap G M n := by
  apply coefficientBar_hom_ext ((F ⋙ G) ⋙ M)
  intro sigma
  rw [coefficientBarι_baseMap]
  simp only [coefficientBarι_map_assoc,
    coefficientBarι_baseMap_assoc, Functor.associator_hom_app,
    Category.id_comp]
  rw [coefficientBarι_baseMap]
  rfl

/-- Simplicial-data coefficient-bar map induced by a source functor. -/
noncomputable def coefficientBarBaseDataMap (F : C ⥤ D) (M : D ⥤ A) :
    coefficientBarData (F ⋙ M) ⟶ coefficientBarData M where
  app := coefficientBarBaseMap F M
  w_δ := coefficientBarBaseMap_naturality_face F M
  w_σ := coefficientBarBaseMap_naturality_degeneracy F M

omit [HasCoproducts.{max uD vD} A] in
/-- Identity formula for coefficient-bar base maps on simplicial data. -/
theorem coefficientBarBaseDataMap_id (M : C ⥤ A) :
    coefficientBarBaseDataMap (Functor.id C) M =
      coefficientBarDataMap (Functor.leftUnitor M).hom := by
  apply SimplicialObject.Data.Hom.ext
  intro n
  exact coefficientBarBaseMap_id M n

/-- Composition formula for coefficient-bar base maps on simplicial data. -/
theorem coefficientBarBaseDataMap_comp
    [HasCoproducts.{max uE vE} A]
    (F : C ⥤ D) (G : D ⥤ E) (M : E ⥤ A) :
    coefficientBarBaseDataMap (F ⋙ G) M =
      coefficientBarDataMap (Functor.associator F G M).hom ≫
        coefficientBarBaseDataMap F (G ⋙ M) ≫
          coefficientBarBaseDataMap G M := by
  apply SimplicialObject.Data.Hom.ext
  intro n
  exact coefficientBarBaseMap_comp F G M n

/-- Simplicial coefficient-bar map induced by a source functor. -/
noncomputable def coefficientBarBaseSimplicialMap
    (F : C ⥤ D) (M : D ⥤ A) :
    coefficientBarSimplicial (F ⋙ M) ⟶ coefficientBarSimplicial M :=
  SimplicialObject.Data.toSimplicialNatTrans
    (coefficientBarBaseDataMap F M)

/-- Degree component of the simplicial coefficient-bar base map. -/
@[simp]
theorem coefficientBarBaseSimplicialMap_app_mk
    (F : C ⥤ D) (M : D ⥤ A) (n : ℕ) :
    (coefficientBarBaseSimplicialMap F M).app (op ⦋n⦌) =
      coefficientBarBaseMap F M n :=
  rfl

/-- Coefficient naturality commutes with reindexing the base category on
the associated simplicial coefficient bars. -/
theorem coefficientBarSimplicialMap_base_naturality
    (F : C ⥤ D) {M N : D ⥤ A} (alpha : M ⟶ N) :
    coefficientBarSimplicialMap (Functor.whiskerLeft F alpha) ≫
        coefficientBarBaseSimplicialMap F N =
      coefficientBarBaseSimplicialMap F M ≫
        coefficientBarSimplicialMap alpha := by
  apply NatTrans.ext
  funext a
  induction a using Opposite.rec with
  | _ a =>
      induction a using SimplexCategory.rec with
      | _ n => exact coefficientBarMap_baseMap_naturality F alpha n

omit [HasCoproducts.{max uD vD} A] in
/-- Identity formula for simplicial coefficient-bar base maps. -/
theorem coefficientBarBaseSimplicialMap_id (M : C ⥤ A) :
    coefficientBarBaseSimplicialMap (Functor.id C) M =
      coefficientBarSimplicialMap (Functor.leftUnitor M).hom := by
  change SimplicialObject.Data.toSimplicialNatTrans
      (coefficientBarBaseDataMap (Functor.id C) M) =
    SimplicialObject.Data.toSimplicialNatTrans
      (coefficientBarDataMap (Functor.leftUnitor M).hom)
  rw [coefficientBarBaseDataMap_id]

/-- Composition formula for simplicial coefficient-bar base maps. -/
theorem coefficientBarBaseSimplicialMap_comp
    [HasCoproducts.{max uE vE} A]
    (F : C ⥤ D) (G : D ⥤ E) (M : E ⥤ A) :
    coefficientBarBaseSimplicialMap (F ⋙ G) M =
      coefficientBarSimplicialMap (Functor.associator F G M).hom ≫
        coefficientBarBaseSimplicialMap F (G ⋙ M) ≫
          coefficientBarBaseSimplicialMap G M := by
  let H := SimplicialObject.Data.toSimplicialFunctor (C := A)
  have h := congrArg H.map (coefficientBarBaseDataMap_comp F G M)
  rw [H.map_comp, H.map_comp] at h
  exact h

section Preadditive

variable [Preadditive A]

/-- Alternating-face coefficient-bar map induced by a source functor. -/
noncomputable def coefficientBarBaseComplexMap (F : C ⥤ D) (M : D ⥤ A) :
    coefficientBarComplex (F ⋙ M) ⟶ coefficientBarComplex M :=
  (alternatingFaceMapComplex A).map (coefficientBarBaseSimplicialMap F M)

/-- Degree component of the alternating coefficient-bar base map. -/
@[simp]
theorem coefficientBarBaseComplexMap_f
    (F : C ⥤ D) (M : D ⥤ A) (n : ℕ) :
    (coefficientBarBaseComplexMap F M).f n = coefficientBarBaseMap F M n := by
  exact alternatingFaceMapComplex_map_f (coefficientBarBaseSimplicialMap F M) n

omit [HasCoproducts.{max uD vD} A] in
/-- Identity formula for alternating coefficient-bar base maps. -/
theorem coefficientBarBaseComplexMap_id (M : C ⥤ A) :
    coefficientBarBaseComplexMap (Functor.id C) M =
      (alternatingFaceMapComplex A).map
        (coefficientBarSimplicialMap (Functor.leftUnitor M).hom) := by
  exact congrArg (alternatingFaceMapComplex A).map
    (coefficientBarBaseSimplicialMap_id M)

/-- Composition formula for alternating coefficient-bar base maps. -/
theorem coefficientBarBaseComplexMap_comp
    [HasCoproducts.{max uE vE} A]
    (F : C ⥤ D) (G : D ⥤ E) (M : E ⥤ A) :
    coefficientBarBaseComplexMap (F ⋙ G) M =
      (alternatingFaceMapComplex A).map
          (coefficientBarSimplicialMap (Functor.associator F G M).hom) ≫
        coefficientBarBaseComplexMap F (G ⋙ M) ≫
          coefficientBarBaseComplexMap G M := by
  let H := alternatingFaceMapComplex A
  have h := congrArg H.map (coefficientBarBaseSimplicialMap_comp F G M)
  rw [H.map_comp, H.map_comp] at h
  exact h

end Preadditive

end CategoryTheory.CategoryHomology
