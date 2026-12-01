/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectLabelPushforwardUniversalProperty

/-!
# Functoriality of label pushforward

For an arbitrary function `a : A → O` between universe-`u` label types, pushforward defines a
functor from simplicial categories labelled by `A` to those labelled by `O`. A source enriched
functor extends to the pushforward presentations. The unit is natural, and the extension/restriction
Hom bijection is natural in both source and target.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward

variable {A O : Type u} (a : A → O)

private theorem restriction_map_id (D : FixedObjects O) :
    LabelRestriction.map a (𝟙 D) = 𝟙 (LabelRestriction.object a D) :=
  (LabelRestriction.functor a).map_id D

private theorem restriction_map_comp {D E H : FixedObjects O} (F : D ⟶ E) (G : E ⟶ H) :
    LabelRestriction.map a (F ≫ G) = LabelRestriction.map a F ≫ LabelRestriction.map a G :=
  (LabelRestriction.functor a).map_comp F G

/--
For a fixed-label enriched functor `F : C ⟶ E` on `A`, the induced enriched map between their
pushforwards along `a`.
-/
def map {C E : FixedObjects A} (F : C ⟶ E) : object a C ⟶ object a E :=
  desc a C (F ≫ unit a E)

/--
For `F : C ⟶ E`, the pushforward units satisfy `unit a C ≫ LabelRestriction.map a (map a F) = F ≫
unit a E`.
-/
theorem unit_naturality {C E : FixedObjects A} (F : C ⟶ E) :
    unit a C ≫ LabelRestriction.map a (map a F) = F ≫ unit a E :=
  unit_desc a C (F ≫ unit a E)

/--
For `a : A → O`, the functor pushing simplicial categories and fixed-label enriched maps on `A`
forward to labels `O`.
-/
def functor : FixedObjects A ⥤ FixedObjects O where
  obj := object a
  map := map a
  map_id C := by
    apply (homEquiv a C (object a C)).injective
    rw [homEquiv_apply, homEquiv_apply, unit_naturality]
    rw [restriction_map_id, Category.id_comp, Category.comp_id]
  map_comp {C E H} F G := by
    apply (homEquiv a _ _).injective
    rw [homEquiv_apply, homEquiv_apply, unit_naturality]
    rw [restriction_map_comp]
    rw [← Category.assoc, unit_naturality]
    exact (Category.assoc F G (unit a H)).trans
      ((congrArg (fun k => F ≫ k) (unit_naturality a G).symm).trans
        (Category.assoc F (unit a E) (LabelRestriction.map a (map a G))).symm)

/--
For `F : C ⟶ E` and `G : object a E ⟶ D`, restriction of `map a F ≫ G` along the unit equals `F`
followed by the restriction of `G`.
-/
theorem homEquiv_source {C E : FixedObjects A} {D : FixedObjects O}
    (F : C ⟶ E) (G : object a E ⟶ D) :
    homEquiv a C D (map a F ≫ G) = F ≫ homEquiv a E D G := by
  rw [homEquiv_apply, homEquiv_apply, restriction_map_comp, ← Category.assoc, unit_naturality]
  exact Category.assoc _ _ _

/--
For `F : object a C ⟶ D` and `G : D ⟶ E`, restriction of `F ≫ G` along the unit equals the
restriction of `F` followed by `LabelRestriction.map a G`.
-/
theorem homEquiv_target {C : FixedObjects A} {D E : FixedObjects O}
    (F : object a C ⟶ D) (G : D ⟶ E) :
    homEquiv a C E (F ≫ G) = homEquiv a C D F ≫ LabelRestriction.map a G := by
  rw [homEquiv_apply, homEquiv_apply, restriction_map_comp]
  exact (Category.assoc _ _ _).symm

end CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward
