/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectPresentations
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectDiagramGenerators

/-!
# A colimit cocone on fixed object labels

For `F : J ⥤ FixedObjects O`, where `O : Type u` and the objects of `J` are small in universe `u`,
present the enriched colimit by the coproduct of stage Hom generators. Relations impose the stage
identities, stage compositions, and diagram transition maps. The morphism universe of `J` is
unrestricted.
-/

noncomputable section
universe u v w
open CategoryTheory Limits MonoidalCategory Opposite

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.DiagramPresentation
open SimplicialQuiver

variable {O : Type u} {J : Type v} [Category.{w} J] [Small.{u} J]
  (F : J ⥤ FixedObjects O)

/--
For `F : J ⥤ FixedObjects O` with universe-`u` small indexing objects, the fixed-label enrichment
presented by its Hom generators and diagram relations.
-/
abbrev object : FixedObjects O := Presentations.object (quiver F) (relations F)

/--
For stage `j` and labels `x y : O`, the map from the stage Hom simplicial set to the presented Hom
simplicial set.
-/
def injectionHom (j : J) (x y : O) : hom (F.obj j) x y ⟶ hom (object F) x y :=
  stageHom F j x y ≫ Presentations.generator (quiver F) (relations F) x y

private theorem injection_identity (j : J) (x : O) :
    identityMap (F.obj j) x ≫ injectionHom F j x x = identityMap (object F) x := by
  ext q a
  cases a
  exact Presentations.relation_eq (quiver F) (relations F) q x x _ _
    (Relation.identity j q x)

private theorem injection_composition (j : J) (x y z : O) :
    compositionMap (F.obj j) x y z ≫ injectionHom F j x z =
      (injectionHom F j x y ⊗ₘ injectionHom F j y z) ≫ compositionMap (object F) x y z := by
  ext q a
  rcases a with ⟨a, b⟩
  exact Presentations.relation_eq (quiver F) (relations F) q x z _ _
    (Relation.composition j q x y z a b)

/--
For stage `j`, the enriched functor from `F.obj j` to the presented colimit on labels `O`.
-/
def injection (j : J) : F.obj j ⟶ object F :=
  ofHomMaps (injectionHom F j) (injection_identity F j) (injection_composition F j)

/--
For stage `j` and labels `x y : O`, the Hom map of `injection F j` is `injectionHom F j x y`.
-/
@[simp]
theorem homMap_injection (j : J) (x y : O) :
    homMap (injection F j) x y = injectionHom F j x y := homMap_ofHomMaps _ _ _ x y

/--
For stage `j` and object `a`, the colimit injection sends `a` to the vertex bearing its label `label
(F.obj j) a`.
-/
@[simp]
theorem injection_obj (j : J) (a : (F.obj j).val) :
    (injection F j).val.obj a = vertex (object F) (label (F.obj j) a) := rfl

private theorem injection_naturality {j k : J} (f : j ⟶ k) (x y : O) :
    homMap (F.map f) x y ≫ injectionHom F k x y = injectionHom F j x y := by
  ext q a
  exact (Presentations.relation_eq (quiver F) (relations F) q x y _ _
    (Relation.diagram f q x y a)).symm

/--
For `O : Type u` and indexing objects small in universe `u`, the enriched cocone with point `object
F` and stage maps `injection F j`; the indexing morphism universe is unrestricted.
-/
def cocone : Cocone F where
  pt := object F
  ι := {
    app := injection F
    naturality j k f := by
      change F.map f ≫ injection F k = injection F j ≫ 𝟙 (object F)
      apply homMaps_ext
      intro x y
      rw [homMap_comp, homMap_comp, homMap_id, Category.comp_id,
        homMap_injection, homMap_injection]
      exact injection_naturality F f x y }

end CategoryTheory.SimplicialEnrichment.FixedObjects.DiagramPresentation
