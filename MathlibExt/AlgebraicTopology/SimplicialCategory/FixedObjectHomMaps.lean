/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectHomLaws

/-!
# Constructing functors from their Hom maps

For simplicial categories labelled by `O`, a family of simplicial Hom maps defines a fixed-label
enriched functor when it preserves identities and composition. The object function is determined by
the labels, and the resulting functor is determined by this family. Endpoint transport identifies
arbitrary carrier objects with their labelled vertices.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects

variable {O : Type u}

/--
For `C : FixedObjects O` and objects `a b : C.val`, the Hom isomorphism induced by the equalities
between those objects and their labelled vertices.
-/
def originalHomIso (C : FixedObjects O) (a b : C.val) :
    (a ⟶[SSet.{u}] b) ≅ hom C (label C a) (label C b) :=
  eqToIso (by change _ = (vertex C (label C a) ⟶[SSet.{u}] vertex C (label C b))
              rw [vertex_label, vertex_label])

/--
For an object `a : C.val`, its endpoint-transport Hom isomorphism sends the enriched identity at `a`
to `identityMap C (label C a)`.
-/
theorem identity_originalHomIso (C : FixedObjects O) (a : C.val) :
    eId SSet.{u} a ≫ (originalHomIso C a a).hom = identityMap C (label C a) :=
  EnrichedHomEqualityTransport.identity (vertex_label C a).symm

/--
For objects `a b c : C.val`, the endpoint-transport Hom isomorphisms commute with enriched
composition at their labels.
-/
theorem composition_originalHomIso (C : FixedObjects O) (a b c : C.val) :
    eComp SSet.{u} a b c ≫ (originalHomIso C a c).hom =
      ((originalHomIso C a b).hom ⊗ₘ (originalHomIso C b c).hom) ≫
        compositionMap C (label C a) (label C b) (label C c) :=
  EnrichedHomEqualityTransport.composition (vertex_label C a).symm
    (vertex_label C b).symm (vertex_label C c).symm

/--
For labelled simplicial categories `C` and `D`, a family `m` of Hom maps preserving identities at
every label and composition at every label triple defines a fixed-label enriched functor.
-/
def ofHomMaps {C D : FixedObjects O} (m : ∀ x y : O, hom C x y ⟶ hom D x y)
    (hi : ∀ x, identityMap C x ≫ m x x = identityMap D x)
    (hc : ∀ x y z, compositionMap C x y z ≫ m x z =
      (m x y ⊗ₘ m y z) ≫ compositionMap D x y z) : C ⟶ D := by
  let F : C.val ⟶ D.val := {
    obj a := vertex D (label C a)
    map a b := (originalHomIso C a b).hom ≫ m (label C a) (label C b)
    map_id a := by
      change eId SSet.{u} a ≫ ((originalHomIso C a a).hom ≫ m (label C a) (label C a)) =
        identityMap D (label C a)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun k => k ≫ m (label C a) (label C a))
          (identity_originalHomIso C a)).trans (hi (label C a)))
    map_comp a b c := by
      change eComp SSet.{u} a b c ≫
          ((originalHomIso C a c).hom ≫ m (label C a) (label C c)) =
        (((originalHomIso C a b).hom ≫ m (label C a) (label C b)) ⊗ₘ
          ((originalHomIso C b c).hom ≫ m (label C b) (label C c))) ≫
            compositionMap D (label C a) (label C b) (label C c)
      rw [← Category.assoc, composition_originalHomIso, Category.assoc,
        hc (label C a) (label C b) (label C c), ← Category.assoc,
        ← tensorHom_comp_tensorHom] }
  refine ⟨F, ?_⟩
  apply IsHomLift.of_fac' forgetObjects (𝟙 O) F C.property D.property
  ext a
  rfl

/--
If the Hom maps `m` preserve identities and composition, the constructed functor sends an object `a
: C.val` to `vertex D (label C a)`.
-/
@[simp]
theorem ofHomMaps_obj {C D : FixedObjects O} (m : ∀ x y : O, hom C x y ⟶ hom D x y)
    (hi : ∀ x, identityMap C x ≫ m x x = identityMap D x)
    (hc : ∀ x y z, compositionMap C x y z ≫ m x z =
      (m x y ⊗ₘ m y z) ≫ compositionMap D x y z) (a : C.val) :
    (ofHomMaps m hi hc).val.obj a = vertex D (label C a) := rfl

private theorem family_cast {C D : FixedObjects O} (m : ∀ x y : O, hom C x y ⟶ hom D x y)
    {x y x' y' : O} (hx : x = x') (hy : y = y') :
    eqToHom (by rw [hx, hy] : hom C x y = hom C x' y') ≫ m x' y' =
      m x y ≫ eqToHom (by rw [hx, hy] : hom D x y = hom D x' y') := by
  cases hx
  cases hy
  simp

/--
If the Hom maps `m` preserve identities and composition, the Hom map of the constructed functor at
`x y` is `m x y`.
-/
@[simp]
theorem homMap_ofHomMaps {C D : FixedObjects O} (m : ∀ x y : O, hom C x y ⟶ hom D x y)
    (hi : ∀ x, identityMap C x ≫ m x x = identityMap D x)
    (hc : ∀ x y z, compositionMap C x y z ≫ m x z =
      (m x y ⊗ₘ m y z) ≫ compositionMap D x y z) (x y : O) :
    homMap (ofHomMaps m hi hc) x y = m x y := by
  have h := family_cast m (label_vertex C x).symm (label_vertex C y).symm
  have h' := congrArg (fun k => k ≫ eqToHom
    (by rw [label_vertex, label_vertex] :
      hom D (label C (vertex C x)) (label C (vertex C y)) = hom D x y)) h
  change eqToHom (by rw [label_vertex, label_vertex] :
      hom C x y = hom C (label C (vertex C x)) (label C (vertex C y))) ≫
    m (label C (vertex C x)) (label C (vertex C y)) ≫
      eqToHom (by rw [label_vertex, label_vertex] :
        hom D (label C (vertex C x)) (label C (vertex C y)) = hom D x y) = m x y
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h'

/--
Fixed-label enriched functors `F` and `G` are equal if `homMap F x y = homMap G x y` for every
ordered pair of labels.
-/
theorem homMaps_ext {C D : FixedObjects O} {F G : C ⟶ D}
    (h : ∀ x y : O, homMap F x y = homMap G x y) : F = G := by
  apply Functor.Fiber.hom_ext
  have ho : ∀ a : C.val, F.val.obj a = G.val.obj a := by
    intro a
    obtain ⟨x, hx⟩ := (verticesEquiv C).surjective a
    change vertex C x = a at hx
    subst a
    exact (map_vertex F x).trans (map_vertex G x).symm
  refine EnrichedFunctor.ext SSet.{u} (F := F.val) (G := G.val) ho ?_
  intro a b
  obtain ⟨x, hx⟩ := (verticesEquiv C).surjective a
  obtain ⟨y, hy⟩ := (verticesEquiv C).surjective b
  change vertex C x = a at hx
  change vertex C y = b at hy
  subst a
  subst b
  apply (cancel_mono (eqToHom (by rw [map_vertex G x, map_vertex G y] :
    (G.val.obj (vertex C x) ⟶[SSet.{u}] G.val.obj (vertex C y)) = hom D x y))).1
  simpa only [homMap, Category.assoc, eqToHom_trans] using h x y

end CategoryTheory.SimplicialEnrichment.FixedObjects
