/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.Linear
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Bilinearity of Tor in linear monoidal abelian categories

The Tor bifunctor of a monoidal abelian category with projective resolutions is additive in
both arguments. If its tensor product is linear over a semiring `R`, Tor is also `R`-linear in
both arguments. In particular, fixing a second coefficient gives a linear map on first-
coefficient morphisms.

The construction uses the native Tor bifunctor and scalar linearity of left derivation. It
requires no flatness, faithfulness, symmetry of the tensor product or equality with Tor
computed in the other variable. All category and scalar universes are independent.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace CategoryTheory

open MonoidalCategory

universe r u v

variable (C : Type u) [Category.{v} C] [Abelian C] [HasProjectiveResolutions C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- The native Tor bifunctor of a monoidal abelian category with projective resolutions is
additive in its first argument. No scalar structure or exactness of tensoring is required. -/
instance Tor_additive (n : ℕ) : (Tor C n).Additive where
  map_add {X Y} f g := by
    change NatTrans.leftDerived ((tensoringLeft C).map (f + g)) n =
      NatTrans.leftDerived ((tensoringLeft C).map f) n +
        NatTrans.leftDerived ((tensoringLeft C).map g) n
    have h : (tensoringLeft C).map (f + g) =
        (tensoringLeft C).map f + (tensoringLeft C).map g := by
      ext Z
      exact MonoidalPreadditive.add_whiskerRight f g
    rw [h, NatTrans.leftDerived_add]

/-- Fixing the first coefficient of Tor in a monoidal abelian category with projective
resolutions gives an additive functor of the second coefficient. -/
instance Tor_obj_additive (X : C) (n : ℕ) : ((Tor C n).obj X).Additive := by
  dsimp only [Tor]
  infer_instance

variable (R : Type r) [Semiring R] [Linear R C] [MonoidalLinear R C]

/-- In an `R`-linear monoidal abelian category with projective resolutions, the native Tor
bifunctor is scalar-linear in its first argument. `R` may be any semiring. -/
instance Tor_linear (n : ℕ) : (Tor C n).Linear R where
  map_smul {X Y} f r := by
    change NatTrans.leftDerived ((tensoringLeft C).map (r • f)) n =
      r • NatTrans.leftDerived ((tensoringLeft C).map f) n
    have h : (tensoringLeft C).map (r • f) = r • (tensoringLeft C).map f := by
      ext Z
      exact MonoidalLinear.smul_whiskerRight r f Z
    rw [h, NatTrans.leftDerived_smul]

/-- Fixing the first coefficient of Tor in an `R`-linear monoidal abelian category gives an
`R`-linear functor of the second coefficient, in every homological degree. -/
instance Tor_obj_linear (X : C) (n : ℕ) : ((Tor C n).obj X).Linear R := by
  dsimp only [Tor]
  infer_instance

/-- For a semiring `R` and an `R`-linear monoidal abelian category with projective resolutions,
the map `f ↦ Tor_n(f, id_Y)` is `R`-linear on first-coefficient morphisms. There is no flatness
or projectivity assumption on either coefficient. -/
def torFirstMapLinear {X X' : C} (Y : C) (n : ℕ) :
    (X ⟶ X') →ₗ[R] (((Tor C n).obj X).obj Y ⟶ ((Tor C n).obj X').obj Y) :=
  (NatTrans.appLinearMap (R := R) Y).comp ((Tor C n).mapLinearMap R)

/-- The first-coefficient linear map is the corresponding component of the native Tor map,
for any `R`-linear monoidal abelian category with projective resolutions. -/
@[simp]
theorem torFirstMapLinear_apply {X X' : C} (Y : C) (n : ℕ) (f : X ⟶ X') :
    torFirstMapLinear C R Y n f = ((Tor C n).map f).app Y := rfl

end CategoryTheory
