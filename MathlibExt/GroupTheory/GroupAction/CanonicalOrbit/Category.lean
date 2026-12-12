/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupAction.CanonicalOrbit.Markers
public import Mathlib.CategoryTheory.IsoCat

/-!
# The canonical orbit category in transporter coordinates
-/

@[expose] public section
open CategoryTheory
universe u
namespace CanonicalOrbit

variable {G : Type u} [Group G] {H K L : Subgroup G}

-- Bundle the existing equivariant function as a morphism of actions on types.
def bundle {X Y : Type u} [MulAction G X] [MulAction G Y] :
    (X →[G] Y) ≃ (Action.ofMulAction G X ⟶ Action.ofMulAction G Y) where
  toFun f := ⟨↾f, fun g => ConcreteCategory.hom_ext _ _ (f.map_smul g)⟩
  invFun f := { toFun := f.hom, map_smul' := fun g x => ConcreteCategory.congr_hom (f.comm g) x }
  left_inv _ := rfl
  right_inv _ := rfl

abbrev decode : Arrow H K ≃ (orbit H ⟶ orbit K) := markEquiv.symm.trans bundle

def identity (H : Subgroup G) : Arrow H H := decode.symm (𝟙 (orbit H))
def compose (a : Arrow H K) (b : Arrow K L) : Arrow H L := decode.symm (decode a ≫ decode b)

lemma decode_id : decode (identity H) = 𝟙 (orbit H) := decode.apply_symm_apply _
lemma decode_comp (a : Arrow H K) (b : Arrow K L) : decode (compose a b) = decode a ≫ decode b :=
  decode.apply_symm_apply _

lemma decode_mk (a : Arrow H K) (g : G) : (decode a).hom (g : G ⧸ H) = g • a.val :=
  mark_build (Y := G ⧸ K) a g

/-- **Composition of orbit maps multiplies their transporter representatives in path order.**
If the first orbit map has marker $aK$ and the second has marker $bL$, the composite has
marker $abL$. Replacing either representative by another of the same coset has no effect;
no normality assumption on the three subgroups is needed.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §4, second and third lemmas, printed p. 24. The composition formula in these
left-coset coordinates is derived here. -/
theorem compose_rep (a b : G) (ha hb) :
    (compose (ofRep (H := H) (K := K) a ha) (ofRep (H := K) (K := L) b hb)).val =
      ((a * b : G) : G ⧸ L) := by
  change ((markEquiv.symm (ofRep b hb)) ((markEquiv.symm (ofRep a ha)) (root H))) = _
  rw [show (markEquiv.symm (ofRep (H := H) (K := K) a ha)) (root H) = (a : G ⧸ K) from
    (mark_build _ 1).trans (one_smul _ _)]
  exact build_rep ..

structure MarkerObject (G : Type u) [Group G] where
  subgroup : Subgroup G

instance markerCategory : Category (MarkerObject G) where
  Hom A B := Arrow A.subgroup B.subgroup
  id A := identity A.subgroup
  comp := compose
  id_comp f := decode.injective (by rw [decode_comp, decode_id, Category.id_comp])
  comp_id f := decode.injective (by rw [decode_comp, decode_id, Category.comp_id])
  assoc f g h := decode.injective (by simp only [decode_comp, Category.assoc])

structure OrbitObject (G : Type u) [Group G] where
  subgroup : Subgroup G

instance orbitCategory : Category (OrbitObject G) where
  Hom A B := orbit A.subgroup ⟶ orbit B.subgroup
  id _ := 𝟙 _
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

variable (G) in
def realization : MarkerObject G ⥤ OrbitObject G where
  obj A := ⟨A.subgroup⟩
  map := decode
  map_id _ := decode_id
  map_comp := decode_comp

/-- **The transporter category is isomorphic to the category of canonical orbits.** The
objects on both sides are indexed by the subgroups of $G$. Transporter cosets give exactly
the equivariant maps between the corresponding left coset spaces, compatibly with identity
and composition. This is a category isomorphism, not a poset of subgroup inclusions.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §4, third lemma, printed p. 24. -/
theorem realization_isIso : (realization G).IsIso := by
  refine { faithful := ⟨fun e => decode.injective e⟩,
           full := ⟨fun a => ⟨decode.symm a, decode.apply_symm_apply a⟩⟩,
           bijective_obj := ?_ }
  exact ⟨fun x y h => by cases x; cases y; simpa [realization] using h,
    fun x => ⟨⟨x.subgroup⟩, rfl⟩⟩

attribute [instance] realization_isIso

end CanonicalOrbit
