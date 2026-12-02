/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Category.Pointed

/-!
# Smash products of pointed simplicial sets

Pointed simplicial sets are `SimplicialObject Pointed`. Composing with `forget Pointed`
gives the underlying `SSet`. In each degree, the smash product quotients the product by
identifying all pairs with a basepoint coordinate, and points the quotient at that class.

See Hovey–Shipley–Smith, [*Symmetric spectra*](https://arxiv.org/pdf/math/9801077),
§1.1 (PDF p. 5).
-/

@[expose] public section

universe u

open CategoryTheory

namespace Pointed

variable (X Y : Pointed.{u})

/-- On the product of two pointed types, identify all pairs in the wedge and no other
 distinct pairs. -/
def smashSetoid : Setoid (X × Y) where
  r p q := p = q ∨
    (p.1 = X.point ∨ p.2 = Y.point) ∧ (q.1 = X.point ∨ q.2 = Y.point)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro p q (h | ⟨hp, hq⟩)
        · exact Or.inl h.symm
        · exact Or.inr ⟨hq, hp⟩
      trans := by
        intro p q r hpq hqr
        rcases hpq with rfl | ⟨hp, hq⟩
        · exact hqr
        rcases hqr with rfl | ⟨_, hr⟩
        · exact Or.inr ⟨hp, hq⟩
        · exact Or.inr ⟨hp, hr⟩ }

/-- The smash product of pointed types, pointed at the class of the pair of basepoints. -/
def smash : Pointed.{u} :=
  Pointed.of (Quotient.mk (smashSetoid X Y) (X.point, Y.point))

/-- The class of a pair in the pointed smash product. -/
def smashMk (p : X × Y) : smash X Y :=
  Quotient.mk (smashSetoid X Y) p

lemma smashMk_eq_smashMk_iff (p q : X × Y) :
    smashMk X Y p = smashMk X Y q ↔
      p = q ∨ (p.1 = X.point ∨ p.2 = Y.point) ∧ (q.1 = X.point ∨ q.2 = Y.point) := by
  change Quotient.mk (smashSetoid X Y) p = Quotient.mk (smashSetoid X Y) q ↔
    (smashSetoid X Y).r p q
  exact ⟨Quotient.exact, Quotient.sound⟩

@[simp]
lemma smashMk_eq_point_iff (p : X × Y) :
    smashMk X Y p = (smash X Y).point ↔ p.1 = X.point ∨ p.2 = Y.point := by
  change smashMk X Y p = smashMk X Y (X.point, Y.point) ↔ _
  rw [smashMk_eq_smashMk_iff]
  constructor
  · rintro (rfl | ⟨hp, _⟩)
    · exact Or.inl rfl
    · exact hp
  · intro hp
    exact Or.inr ⟨hp, Or.inl rfl⟩

variable {X Y} {X' Y' X'' Y'' : Pointed.{u}}

/-- A pair of pointed maps induces a pointed map of smash products. -/
def smashMap (f : X ⟶ X') (g : Y ⟶ Y') : smash X Y ⟶ smash X' Y' where
  toFun := Quotient.lift
    (fun p : X × Y => smashMk X' Y' (f.toFun p.1, g.toFun p.2)) (by
      intro p q h
      change p = q ∨
        (p.1 = X.point ∨ p.2 = Y.point) ∧ (q.1 = X.point ∨ q.2 = Y.point) at h
      rcases h with rfl | ⟨hp, hq⟩
      · rfl
      · have preservesWedge (a : X × Y) (ha : a.1 = X.point ∨ a.2 = Y.point) :
            f.toFun a.1 = X'.point ∨ g.toFun a.2 = Y'.point :=
          ha.imp (fun hx => (congrArg f.toFun hx).trans f.map_point)
            (fun hy => (congrArg g.toFun hy).trans g.map_point)
        exact (smashMk_eq_smashMk_iff X' Y' _ _).2
          (Or.inr ⟨preservesWedge p hp, preservesWedge q hq⟩))
  map_point := by
    change smashMk X' Y' (f.toFun X.point, g.toFun Y.point) = (smash X' Y').point
    exact (smashMk_eq_point_iff X' Y' _).2 (Or.inl f.map_point)

@[simp]
lemma smashMap_smashMk (f : X ⟶ X') (g : Y ⟶ Y') (p : X × Y) :
    (smashMap f g).toFun (smashMk X Y p) =
      smashMk X' Y' (f.toFun p.1, g.toFun p.2) := rfl

@[simp]
lemma smashMap_id (X Y : Pointed.{u}) :
    smashMap (𝟙 X) (𝟙 Y) = 𝟙 (smash X Y) := by
  apply Pointed.Hom.ext
  funext q
  refine Quotient.inductionOn (q : Quotient (smashSetoid X Y)) ?_
  rintro ⟨x, y⟩
  rfl

lemma smashMap_comp (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    smashMap (f ≫ f') (g ≫ g') = smashMap f g ≫ smashMap f' g' := by
  apply Pointed.Hom.ext
  funext q
  refine Quotient.inductionOn (q : Quotient (smashSetoid X Y)) ?_
  intro p
  rfl

end Pointed

namespace CategoryTheory.SimplicialObject

/-- The smash product of pointed simplicial sets. Its simplices are the degreewise product
modulo the wedge, and every simplicial operator acts on representatives coordinatewise. -/
def smash (X Y : SimplicialObject Pointed.{u}) : SimplicialObject Pointed.{u} where
  obj n := Pointed.smash (X.obj n) (Y.obj n)
  map f := Pointed.smashMap (X.map f) (Y.map f)
  map_id n := by simp only [Functor.map_id, Pointed.smashMap_id]
  map_comp f g := by simp only [Functor.map_comp, Pointed.smashMap_comp]

@[simp]
lemma smash_map_smashMk (X Y : SimplicialObject Pointed.{u})
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (p : X.obj n × Y.obj n) :
    ((smash X Y).map f).toFun (Pointed.smashMk (X.obj n) (Y.obj n) p) =
      Pointed.smashMk (X.obj m) (Y.obj m) ((X.map f).toFun p.1, (Y.map f).toFun p.2) :=
  Pointed.smashMap_smashMk (X.map f) (Y.map f) p

end CategoryTheory.SimplicialObject
