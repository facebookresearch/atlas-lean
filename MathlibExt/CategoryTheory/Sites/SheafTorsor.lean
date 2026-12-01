/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Torsors under a sheaf of modules

Let `J` be a Grothendieck topology on a category `C` and `M` a sheaf of `R`-modules on `C`. An
`M`-torsor (`CategoryTheory.SheafTorsor M`) is a sheaf of sets `P` with a right action of `M`,
`P(U) × M(U) → P(U)` natural in `U`, such that

* for every `U` and every `p ∈ P(U)`, the map `M(U) → P(U)`, `m ↦ p · m`, is bijective, and
* `P` is locally nonempty: for every object `X`, the arrows `Y ⟶ X` with `P(Y)` nonempty form a
  covering sieve of `X`.

Since the first condition is asked of every object `U`, for a section `p ∈ P(U)` the morphism
`M|_U → P|_U`, `m ↦ p|_V · m`, is an isomorphism: this is the usual notion of a torsor (principal
homogeneous sheaf) of the Stacks Project, Definition 21.4.1 (Tag 03AH), for an abelian sheaf `M`,
there written with a left action.

* `CategoryTheory.SheafTorsor.Hom` and the category of `M`-torsors, whose morphisms are the
  equivariant morphisms of sheaves of sets;
* `CategoryTheory.SheafTorsor.trivial`: the trivial torsor `M`, acting on itself by addition;
* `CategoryTheory.SheafTorsor.twist`: for an automorphism `s` of `M`, the torsor `P^s`, the same
  sheaf with `m` acting as `p ↦ p · s(m)`.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]

/-- The sieve on `X` of the arrows `Y ⟶ X` such that `P(Y)` is nonempty. -/
def Presheaf.nonemptySieve (P : Cᵒᵖ ⥤ Type w) (X : C) : Sieve X where
  arrows Y _ := Nonempty (P.obj (op Y))
  downward_closed {_ _} _ h g := ⟨P.map g.op h.some⟩

/-- A **torsor** under a sheaf of `R`-modules `M` on a site: a sheaf of sets `P` with a right
action `act U : P(U) → M(U) → P(U)` of `M`, natural in `U`, such that each map `m ↦ act U p m` is
a bijection `M(U) → P(U)`, and such that `P` is locally nonempty: for every object `X`, the arrows
`Y ⟶ X` with `P(Y)` nonempty form a covering sieve. -/
structure SheafTorsor (M : Sheaf J (ModuleCat.{w} R)) where
  /-- The underlying sheaf of sets. -/
  P : Sheaf J (Type w)
  /-- The right action of `M` on `P`. -/
  act : ∀ U : Cᵒᵖ, P.obj.obj U → M.obj.obj U → P.obj.obj U
  act_zero : ∀ (U : Cᵒᵖ) (p : P.obj.obj U), act U p 0 = p
  act_add : ∀ (U : Cᵒᵖ) (p : P.obj.obj U) (m m' : M.obj.obj U),
    act U p (m + m') = act U (act U p m) m'
  act_map : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (p : P.obj.obj U) (m : M.obj.obj U),
    P.obj.map f (act U p m) = act V (P.obj.map f p) ((M.obj.map f).hom m)
  bijective : ∀ (U : Cᵒᵖ) (p : P.obj.obj U), Function.Bijective (act U p)
  locallyNonempty : ∀ X : C, Presheaf.nonemptySieve P.obj X ∈ J X

namespace SheafTorsor

variable {M : Sheaf J (ModuleCat.{w} R)}

/-- A morphism of `M`-torsors: a morphism of the underlying sheaves of sets commuting with the
actions. -/
@[ext]
structure Hom (T T' : SheafTorsor M) where
  /-- The underlying morphism of sheaves of sets. -/
  hom : T.P ⟶ T'.P
  comm : ∀ (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U),
    hom.hom.app U (T.act U p m) = T'.act U (hom.hom.app U p) m

/-- The category of `M`-torsors. -/
instance : Category (SheafTorsor M) where
  Hom := Hom
  id T := ⟨𝟙 T.P, fun _ _ _ ↦ rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun U p m ↦ by
    change g.hom.hom.app U (f.hom.hom.app U (_)) = _
    rw [f.comm, g.comm]
    rfl⟩

-- Morphisms of torsors are determined by their underlying morphisms of sheaves.
@[ext]
lemma hom_ext {T T' : SheafTorsor M} {f g : T ⟶ T'} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

-- The identity of a torsor.
@[simp]
lemma id_hom (T : SheafTorsor M) : Hom.hom (𝟙 T) = 𝟙 T.P := rfl

-- Composition of morphisms of torsors.
@[simp]
lemma comp_hom {T T' T'' : SheafTorsor M} (f : T ⟶ T') (g : T' ⟶ T'') :
    Hom.hom (f ≫ g) = f.hom ≫ g.hom := rfl

-- A morphism of torsors commutes with the actions.
lemma hom_act {T T' : SheafTorsor M} (f : T ⟶ T') (U : Cᵒᵖ) (p : T.P.obj.obj U)
    (m : M.obj.obj U) :
    f.hom.hom.app U (T.act U p m) = T'.act U (f.hom.hom.app U p) m :=
  Hom.comm f U p m

variable (M) in
/-- The **trivial** `M`-torsor: the sheaf of sets underlying `M`, on which `M` acts by
addition. -/
noncomputable def trivial [J.HasSheafCompose (forget (ModuleCat.{w} R))] : SheafTorsor M where
  P := (sheafCompose J (forget (ModuleCat.{w} R))).obj M
  act U p m := (show M.obj.obj U from p) + m
  act_zero U p := add_zero (show M.obj.obj U from p)
  act_add U p m m' := (add_assoc (show M.obj.obj U from p) m m').symm
  act_map {U _} f p m := map_add (M.obj.map f).hom (show M.obj.obj U from p) m
  bijective U p := (Equiv.addLeft (show M.obj.obj U from p)).bijective
  locallyNonempty X := by
    convert J.top_mem X
    ext Y g
    simpa using ⟨(0 : M.obj.obj (op Y))⟩

-- The trivial torsor acts by addition.
lemma trivial_act [J.HasSheafCompose (forget (ModuleCat.{w} R))] (U : Cᵒᵖ) (p m : M.obj.obj U) :
    (trivial M).act U (show (trivial M).P.obj.obj U from p) m = p + m := rfl

/-- The linear automorphism of `M(U)` induced by an automorphism `s` of `M`. -/
noncomputable def sectionEquiv (s : M ≅ M) (U : Cᵒᵖ) : M.obj.obj U ≃ₗ[R] M.obj.obj U :=
  (((sheafToPresheaf J _).mapIso s).app U).toLinearEquiv

-- `sectionEquiv s U` is `s` on sections over `U`.
@[simp]
lemma sectionEquiv_apply (s : M ≅ M) (U : Cᵒᵖ) (m : M.obj.obj U) :
    sectionEquiv s U m = (s.hom.hom.app U).hom m := rfl

-- `sectionEquiv s` commutes with restriction.
lemma sectionEquiv_naturality (s : M ≅ M) {U V : Cᵒᵖ} (f : U ⟶ V) (m : M.obj.obj U) :
    sectionEquiv s V ((M.obj.map f).hom m) = (M.obj.map f).hom (sectionEquiv s U m) := by
  simp only [sectionEquiv_apply]
  exact congrArg (fun φ ↦ ModuleCat.Hom.hom φ m) (s.hom.hom.naturality f)

/-- The **twist** `P^s` of an `M`-torsor `P` by an automorphism `s` of `M`: the same sheaf of sets,
on which `m` acts as `p ↦ p · s(m)`. -/
noncomputable def twist (T : SheafTorsor M) (s : M ≅ M) : SheafTorsor M where
  P := T.P
  act U p m := T.act U p (sectionEquiv s U m)
  act_zero U p := by simp only [map_zero, T.act_zero]
  act_add U p m m' := by simp only [map_add, T.act_add]
  act_map f p m := by rw [T.act_map, sectionEquiv_naturality]
  bijective U p := (T.bijective U p).comp (sectionEquiv s U).bijective
  locallyNonempty := T.locallyNonempty

-- The twist has the same underlying sheaf.
@[simp]
lemma twist_P (T : SheafTorsor M) (s : M ≅ M) : (T.twist s).P = T.P := rfl

-- The twist acts through `s`.
lemma twist_act (T : SheafTorsor M) (s : M ≅ M) (U : Cᵒᵖ) (p : T.P.obj.obj U)
    (m : M.obj.obj U) : (T.twist s).act U p m = T.act U p ((s.hom.hom.app U).hom m) := rfl

end SheafTorsor

end CategoryTheory
