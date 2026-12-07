/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Basic
public import MathlibExt.CategoryTheory.Tricategory.Duality.Op

/-!
# Square-tensor transport and `Op` composition bridge

Square-tensor transport and `Op` composition bridges.

-/

@[expose] public section

namespace CategoryTheory

namespace TricategoryStruct

open Bicategory

universe x w v u

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B] {a b c : B}

/-- `squareTensorRight` transported along equalities of the two 1-cells its square
straddles, expressed as an `eqToHom`-sandwiched equality of `hom`s. -/
theorem squareTensorRight_heq {m n m' n' : a ⟶ b} {p : m ⟶ m'} {q Q : m' ⟶ n'}
    {p' P' : m ⟶ n} {q' : n ⟶ n'} (hq : q = Q) (hp : p' = P')
    (s : p ≫ q ≅ p' ≫ q') (S : p ≫ Q ≅ P' ≫ q') (hs : HEq s S)
    {X Y : b ⟶ c} (w : X ⟶ Y) :
    (squareTensorRight s w).hom
      = eqToHom (by rw [hq]) ≫ (squareTensorRight S w).hom ≫ eqToHom (by rw [hp]) := by
  subst hq; subst hp; rw [eq_of_heq hs]; simp

/-- `squareTensorLeft` transported along equalities of the two 1-cells its square
straddles, expressed as an `eqToHom`-sandwiched equality of `hom`s. -/
theorem squareTensorLeft_heq {X Y : a ⟶ b} (w : X ⟶ Y) {m n m' n' : b ⟶ c}
    {p : m ⟶ m'} {q Q : m' ⟶ n'} {p' P' : m ⟶ n} {q' : n ⟶ n'} (hq : q = Q) (hp : p' = P')
    (s : p ≫ q ≅ p' ≫ q') (S : p ≫ Q ≅ P' ≫ q') (hs : HEq s S) :
    (squareTensorLeft w s).hom
      = eqToHom (by rw [hq]) ≫ (squareTensorLeft w S).hom ≫ eqToHom (by rw [hp]) := by
  subst hq; subst hp; rw [eq_of_heq hs]; simp

/-- `squareTensorRight_heq` in `HEq` form, for feeding compositional splitters. -/
theorem squareTensorRight_heq' {m n m' n' : a ⟶ b} {p : m ⟶ m'} {q Q : m' ⟶ n'}
    {p' P' : m ⟶ n} {q' : n ⟶ n'} (hq : q = Q) (hp : p' = P')
    (s : p ≫ q ≅ p' ≫ q') (S : p ≫ Q ≅ P' ≫ q') (hs : HEq s S)
    {X Y : b ⟶ c} (w : X ⟶ Y) :
    HEq (squareTensorRight s w) (squareTensorRight S w) := by
  subst hq; subst hp; rw [eq_of_heq hs]

/-- `squareTensorLeft_heq` in `HEq` form. -/
theorem squareTensorLeft_heq' {X Y : a ⟶ b} (w : X ⟶ Y) {m n m' n' : b ⟶ c}
    {p : m ⟶ m'} {q Q : m' ⟶ n'} {p' P' : m ⟶ n} {q' : n ⟶ n'} (hq : q = Q) (hp : p' = P')
    (s : p ≫ q ≅ p' ≫ q') (S : p ≫ Q ≅ P' ≫ q') (hs : HEq s S) :
    HEq (squareTensorLeft w s) (squareTensorLeft w S) := by
  subst hq; subst hp; rw [eq_of_heq hs]

end TricategoryStruct

end CategoryTheory

namespace CategoryTheory

namespace TriDual

namespace Op

open Bicategory TricategoryStruct

universe x w v u

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]

/-- `comp'Op`'s compositor is `comp'`'s, at swapped arguments.
Not `rfl`: `comp'Op` is `swap ⋙ comp'` and `Pseudofunctor.comp` inserts a
`comp'.map₂ (𝟙 _)`. The `𝟙` is `Prod.swap`'s `eqToHom`, which reduces,
so the goal typechecks after unfolding. -/
theorem mapComp_op {a b c : Op B} {X Y Z : a ⟶ b} {m n r : b ⟶ c}
    (f₁ : X ⟶ Y) (f₂ : m ⟶ n) (g₁ : Y ⟶ Z) (g₂ : n ⟶ r) :
    (TricategoryStruct.comp' (B := Op B)).mapComp
        (a := (X, m)) (b := (Y, n)) (c := (Z, r)) (f₁, f₂) (g₁, g₂)
      = (TricategoryStruct.comp' (B := B)).mapComp
          (a := (m, X)) (b := (n, Y)) (c := (r, Z)) (f₂, f₁) (g₂, g₁) := by
  dsimp only [TricategoryStruct.comp', TriDual.Op.tricategoryStruct, TriDual.Op.comp'Op,
    Pseudofunctor.comp, Bicategory.Prod.swap, StrictlyUnitaryPseudofunctor.toPseudofunctor,
    StrictPseudofunctor.toStrictlyUnitaryPseudofunctor, StrictPseudofunctor.mk',
    Pseudofunctor.mapComp, Iso.trans, Iso.refl]
  dsimp
  refine Iso.ext ?_
  simp only [← prod_id, Functor.map_id]
  -- The remaining goal is 𝟙 ≫ _ = _, closed by `id_comp`.
  exact Category.id_comp _

/-- The `Op` bridge, left form. Both sides have literally the same type. -/
theorem squareTensorLeft_op {a b c : Op B} {X Y : a ⟶ b} (w : X ⟶ Y)
    {m n m' n' : b ⟶ c} {p : m ⟶ m'} {q : m' ⟶ n'} {p' : m ⟶ n} {q' : n ⟶ n'}
    (s : p ≫ q ≅ p' ≫ q') :
    squareTensorLeft (B := Op B) w s = squareTensorRight (B := B) s w := by
  refine Iso.ext ?_
  dsimp only [squareTensorLeft, squareTensorRight, Iso.trans_hom, Iso.symm_hom]
  rw [mapComp_op, mapComp_op]
  rfl

/-- The `Op` bridge, right form. -/
theorem squareTensorRight_op {a b c : Op B} {m n m' n' : a ⟶ b}
    {p : m ⟶ m'} {q : m' ⟶ n'} {p' : m ⟶ n} {q' : n ⟶ n'} (s : p ≫ q ≅ p' ≫ q')
    {X Y : b ⟶ c} (w : X ⟶ Y) :
    squareTensorRight (B := Op B) s w = squareTensorLeft (B := B) w s := by
  refine Iso.ext ?_
  dsimp only [squareTensorLeft, squareTensorRight, Iso.trans_hom, Iso.symm_hom]
  rw [mapComp_op, mapComp_op]
  rfl

end Op

end TriDual

end CategoryTheory
