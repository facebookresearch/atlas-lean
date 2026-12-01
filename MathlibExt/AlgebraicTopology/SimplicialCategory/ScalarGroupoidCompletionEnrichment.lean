/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarGroupoidCompletionHoms

/-!
# Enrichment by degreewise groupoid completion

For a small simplicial category `C`, taking the free groupoid on its category of Hom simplices in
each degree gives a simplicial enrichment on the objects of `C`. The completed identities,
composition and inversion commute with simplex operators. In each degree, the inverse and
composition maps satisfy the groupoid inverse identities.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion

variable (C : Carrier.{u})

/-- For a simplicial category `C` and object `x`, the simplicial identity map whose degree-`q`
component is the identity at the image of `x` in the completed degreewise category. -/
def idMap (x : C) : 𝟙_ SSet.{u} ⟶ hom C x x where
  app q := ↾fun _ => 𝟙 (vertex C q x)
  naturality q r f := by
    ext a
    exact (Functor.map_id (operator C f) (vertex C q x)).symm

/-- For objects `x,y,z` of a simplicial category `C`, the simplicial composition map given by
composition in the groupoid completion of each degreewise category. -/
def compMap (x y z : C) : hom C x y ⊗ hom C y z ⟶ hom C x z where
  app q := ↾fun a => a.1 ≫ a.2
  naturality q r f := by
    ext a
    exact (Functor.map_comp (operator C f) a.1 a.2).symm

/-- For objects `x,y` of a simplicial category `C`, the simplicial map from the completed Hom at
`x,y` to that at `y,x`, given by degreewise inversion. -/
def inverseMap (x y : C) : hom C x y ⟶ hom C y x where
  app q := ↾fun a => @Groupoid.inv (category C q) inferInstance (vertex C q x) (vertex C q y) a
  naturality q r f := by
    ext a
    let _ : IsIso a := @IsIso.of_groupoid (category C q) inferInstance (vertex C q x)
      (vertex C q y) a
    let _ : IsIso ((operator C f).map a) := @IsIso.of_groupoid (category C r) inferInstance
      ((operator C f).obj (vertex C q x)) ((operator C f).obj (vertex C q y)) ((operator C f).map a)
    change Groupoid.inv ((operator C f).map a) = (operator C f).map (Groupoid.inv a)
    exact (Groupoid.inv_eq_inv ((operator C f).map a)).trans
      ((Functor.map_inv (operator C f) a).symm.trans
        (congrArg (fun b => (operator C f).map b) (Groupoid.inv_eq_inv a).symm))

/-- For a simplicial category `C`, the simplicial enrichment on its objects obtained by degreewise
groupoid completion of its evaluated Hom categories. -/
@[instance_reducible]
def enrichment : EnrichedCategory SSet.{u} C where
  Hom := hom C
  id := idMap C
  comp := compMap C
  id_comp x y := by
    ext q a
    exact Category.id_comp a
  comp_id x y := by
    ext q a
    exact Category.comp_id a
  assoc x y z t := by
    ext q a
    exact Category.assoc a.1 a.2.1 a.2.2

/-- For a simplicial category `C`, its bundled degreewise groupoid completion, with the objects of
`C`. -/
def object : Carrier.{u} := by
  let _ : EnrichedCategory SSet.{u} C := enrichment C
  exact SimplicialEnrichment.of C

/-- For objects `x,y` of the degreewise completion of `C`, its enriched Hom object equals `hom C x
y`. -/
theorem object_hom (x y : object C) : (x ⟶[SSet.{u}] y) = hom C x y := rfl

/-- For degree `q`, objects `x,y` of `C` and a completed Hom simplex `a` from `x` to `y`, its
inverse followed by `a` is the completed identity at `y`. -/
theorem inverse_comp (q : SimplexCategoryᵒᵖ) (x y : C) (a : (hom C x y).obj q) :
    (compMap C y x y).app q ((inverseMap C x y).app q a, a) = (idMap C y).app q PUnit.unit :=
  @Groupoid.inv_comp (category C q) inferInstance (vertex C q x) (vertex C q y) a

/-- For degree `q`, objects `x,y` of `C` and a completed Hom simplex `a` from `x` to `y`, `a`
followed by its inverse is the completed identity at `x`. -/
theorem comp_inverse (q : SimplexCategoryᵒᵖ) (x y : C) (a : (hom C x y).obj q) :
    (compMap C x y x).app q (a, (inverseMap C x y).app q a) = (idMap C x).app q PUnit.unit :=
  @Groupoid.comp_inv (category C q) inferInstance (vertex C q x) (vertex C q y) a

/-- For objects `x,y` of `C`, inversion of completed Hom simplices followed by inversion back is
the identity on `hom C x y`. -/
theorem inverseMap_involutive (x y : C) : inverseMap C x y ≫ inverseMap C y x = 𝟙 (hom C x y) := by
  ext q a
  exact (@Groupoid.invEquiv (category C q) inferInstance (vertex C q x) (vertex C q y)).left_inv a

end CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion
