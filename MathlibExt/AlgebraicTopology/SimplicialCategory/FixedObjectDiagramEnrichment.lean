/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectHomLaws
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# Hom diagrams as a diagram-valued enrichment

For a diagram `F : J ⥤ FixedObjects O` indexed by any category `J`, its Hom simplicial sets assemble
into functors `J ⥤ SSet.{u}`. Stage identities and compositions give an enrichment of `O` in the
pointwise monoidal category `J ⥤ SSet.{u}`. No size or limit-existence hypothesis on `J` is
required.
-/

noncomputable section
universe u v w
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects

variable {O : Type u} {J : Type v} [Category.{w} J]
  (F : J ⥤ FixedObjects O)

/--
For labels `x y : O`, the simplicial-set diagram whose value at `j` is `hom (F.obj j) x y` and whose
transition maps are induced by `F`.
-/
def homDiagram (x y : O) : J ⥤ SSet.{u} := F ⋙ evaluation x y

/--
For a label `x`, the identity map in the pointwise Hom diagram, given at each stage by its enriched
identity.
-/
def diagramIdentity (x : O) : 𝟙_ (J ⥤ SSet.{u}) ⟶ homDiagram F x x where
  app j := identityMap (F.obj j) x
  naturality j k f := by
    change 𝟙 _ ≫ identityMap (F.obj k) x = identityMap (F.obj j) x ≫ homMap (F.map f) x x
    exact (Category.id_comp _).trans (identityMap_homMap (F.map f) x).symm

/--
For labels `x y z : O`, the map of Hom diagrams given at every stage by enriched composition.
-/
def diagramComposition (x y z : O) : homDiagram F x y ⊗ homDiagram F y z ⟶ homDiagram F x z where
  app j := compositionMap (F.obj j) x y z
  naturality j k f := by
    change (homMap (F.map f) x y ⊗ₘ homMap (F.map f) y z) ≫
      compositionMap (F.obj k) x y z = compositionMap (F.obj j) x y z ≫ homMap (F.map f) x z
    exact (compositionMap_homMap (F.map f) x y z).symm

/--
The enrichment of `O` in `J ⥤ SSet.{u}` with Hom diagrams, identities, and composition defined
pointwise from `F`.
-/
@[instance_reducible]
def diagramEnrichment : EnrichedCategory (J ⥤ SSet.{u}) O where
  Hom := homDiagram F
  id := diagramIdentity F
  comp := diagramComposition F
  id_comp x y := by
    apply NatTrans.ext
    funext j
    change (λ_ (hom (F.obj j) x y)).inv ≫ identityMap (F.obj j) x ▷ _ ≫
      compositionMap (F.obj j) x x y = 𝟙 _
    exact e_id_comp SSet.{u} (vertex (F.obj j) x) (vertex (F.obj j) y)
  comp_id x y := by
    apply NatTrans.ext
    funext j
    change (ρ_ (hom (F.obj j) x y)).inv ≫ _ ◁ identityMap (F.obj j) y ≫
      compositionMap (F.obj j) x y y = 𝟙 _
    exact e_comp_id SSet.{u} (vertex (F.obj j) x) (vertex (F.obj j) y)
  assoc a b c d := by
    apply NatTrans.ext
    funext j
    change (α_ (hom (F.obj j) a b) (hom (F.obj j) b c) (hom (F.obj j) c d)).inv ≫
      compositionMap (F.obj j) a b c ▷ _ ≫ compositionMap (F.obj j) a c d =
        _ ◁ compositionMap (F.obj j) b c d ≫ compositionMap (F.obj j) a b d
    exact e_assoc SSet.{u} (vertex (F.obj j) a) (vertex (F.obj j) b)
      (vertex (F.obj j) c) (vertex (F.obj j) d)

/--
For labels `x y : O`, the Hom object of `diagramEnrichment F` is `homDiagram F x y`.
-/
theorem diagramEnrichment_hom (x y : O) : (diagramEnrichment F).Hom x y = homDiagram F x y := rfl

/--
For labels `x y : O` and stage `j`, the value of `homDiagram F x y` at `j` is `hom (F.obj j) x y`.
-/
@[simp]
theorem homDiagram_obj (x y : O) (j : J) : (homDiagram F x y).obj j = hom (F.obj j) x y := rfl

/--
For labels `x y : O` and `f : j ⟶ k`, the Hom-diagram transition map is `homMap (F.map f) x y`.
-/
@[simp]
theorem homDiagram_map (x y : O) {j k : J} (f : j ⟶ k) :
    (homDiagram F x y).map f = homMap (F.map f) x y := rfl

end CategoryTheory.SimplicialEnrichment.FixedObjects
