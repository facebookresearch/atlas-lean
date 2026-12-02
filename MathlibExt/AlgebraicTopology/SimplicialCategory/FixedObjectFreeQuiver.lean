/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectHomMaps
import MathlibExt.AlgebraicTopology.SimplicialCategory.FreeUniversalProperty

/-!
# Free simplicial categories on a quiver

For a simplicial quiver on `O : Type u`, finite paths form a simplicial category labelled by `O`. A
family of maps from generating Hom objects to a target enrichment extends uniquely to a fixed-label
enriched functor. Componentwise quiver maps therefore induce functors between free categories.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.FreeQuiver
open SimplicialQuiver

variable {O : Type u}

/--
For a simplicial quiver `Q` on `O`, its free labelled simplicial category of finite paths.
-/
abbrev object (Q : Data O) : FixedObjects O := ⟨free Q, rfl⟩

/--
For a simplicial quiver `Q` and labels `x y : O`, the inclusion of generating Hom simplices as
length-one paths.
-/
abbrev generator (Q : Data O) (x y : O) : Q.Hom x y ⟶ hom (object Q) x y :=
  SimplicialQuiver.generator Q x y

/--
For a simplicial quiver `Q`, labelled target `D`, and maps `m` from each generating Hom object to
`hom D x y`, the enriched extension from the free category to `D`.
-/
def extend (Q : Data O) (D : FixedObjects O) (m : ∀ x y : O, Q.Hom x y ⟶ hom D x y) :
    object Q ⟶ D := by
  let I : Interpretation Q D.val := ⟨vertex D, m⟩
  let F : (object Q).val ⟶ D.val := I.extend
  refine ⟨F, ?_⟩
  apply IsHomLift.of_fac' forgetObjects (𝟙 O) F rfl D.property
  ext x
  rfl

/--
For generating Hom maps `m`, composing the generator inclusion with the Hom map of `extend Q D m`
gives `m x y` at each ordered pair.
-/
theorem generator_extend (Q : Data O) (D : FixedObjects O)
    (m : ∀ x y : O, Q.Hom x y ⟶ hom D x y) (x y : O) :
    generator Q x y ≫ homMap (extend Q D m) x y = m x y := by
  let I : Interpretation Q D.val := ⟨vertex D, m⟩
  change SimplicialQuiver.generator Q x y ≫ (I.evalHom x y ≫ 𝟙 (hom D x y)) = m x y
  rw [Category.comp_id]
  exact I.generator_eval x y

set_option backward.isDefEq.respectTransparency.types false in
/--
Two fixed-label enriched functors from the free category on `Q` are equal if their Hom maps agree
after every generating inclusion.
-/
theorem generators_ext (Q : Data O) {D : FixedObjects O} {F G : object Q ⟶ D}
    (h : ∀ x y : O, generator Q x y ≫ homMap F x y = generator Q x y ≫ homMap G x y) :
    F = G := by
  rcases F with ⟨F, hF⟩
  rcases G with ⟨G, hG⟩
  rcases F with ⟨objF, mapF, idF, compF⟩
  rcases G with ⟨objG, mapG, idG, compG⟩
  have hoF : objF = vertex D := funext fun a =>
    map_vertex (C := object Q) (D := D) ⟨⟨objF, mapF, idF, compF⟩, hF⟩ a
  have hoG : objG = vertex D := funext fun a =>
    map_vertex (C := object Q) (D := D) ⟨⟨objG, mapG, idG, compG⟩, hG⟩ a
  subst objF
  subst objG
  apply Functor.Fiber.hom_ext
  apply (interpretationEquiv Q).injective
  change Interpretation.mk (vertex D) (fun x y => SimplicialQuiver.generator Q x y ≫ mapF x y) =
    Interpretation.mk (vertex D) (fun x y => SimplicialQuiver.generator Q x y ≫ mapG x y)
  apply congrArg (Interpretation.mk (vertex D))
  funext x y
  have hh := h x y
  change SimplicialQuiver.generator Q x y ≫ (mapF x y ≫ 𝟙 (hom D x y)) =
    SimplicialQuiver.generator Q x y ≫ (mapG x y ≫ 𝟙 (hom D x y)) at hh
  simpa only [Category.comp_id] using hh

/--
For componentwise simplicial-quiver maps `i`, the induced fixed-label enriched functor between the
free categories.
-/
def map {Q R : Data O} (i : ∀ x y : O, Q.Hom x y ⟶ R.Hom x y) : object Q ⟶ object R :=
  extend Q (object R) (fun x y => i x y ≫ generator R x y)

/--
For componentwise quiver maps `i`, the induced free functor maps each generator by `i x y` followed
by the target generating inclusion.
-/
theorem generator_map {Q R : Data O} (i : ∀ x y : O, Q.Hom x y ⟶ R.Hom x y) (x y : O) :
    generator Q x y ≫ homMap (map i) x y = i x y ≫ generator R x y :=
  generator_extend Q (object R) _ x y

end CategoryTheory.SimplicialEnrichment.FixedObjects.FreeQuiver
