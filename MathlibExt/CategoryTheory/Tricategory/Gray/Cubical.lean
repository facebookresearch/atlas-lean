/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
Gurski, *An Algebraic Theory of Tricategories*, **Chapter 5**, §5.2.

# Cubical functors, the interchanger `γ`, and the `abc → cba` hexagon

A functor `F : A₁ × ⋯ × Aₙ → B` of 2-categories is **cubical** (Gurski Def 5.2.1) when the
comparison 2-cell `φ` at a composable pair `(f₁,…,fₙ)(g₁,…,gₙ)` is an identity whenever, for all
`i > j`, either `gᵢ` or `fⱼ` is an identity.  That definition is a *property* of a weak functor and
is useless for building anything.  Gurski therefore reformulates it, and it is the reformulation
that this file mechanises:

* **Proposition 5.2.2** — a cubical functor of two variables is *exactly* a pair of families of
  strict 2-functors agreeing on objects, plus an invertible 2-cell `γ_{f,g}` which is the identity
  when either argument is, subject to **three axioms**: naturality of `γ`, and additivity of `γ`
  in each variable.
* **Proposition 5.2.3** — a cubical functor of three variables is three compatible 2-variable ones
  subject to **one further axiom**: the hexagon comparing *the two ways of switching three 1-cells
  from `abc` to `cba`*.  This is the axiom Gurski's Theorem 10.2.2 turns on.

`γ` is the **interchanger**.  It is the entire content of the Gray tensor product: by Theorem 5.2.6
the tensor `A ⊗ B` is precisely the target of the *universal* cubical functor `A × B → A ⊗ B`, so
"cubical functor out of `A × B`" and "strict 2-functor out of `A ⊗ B`" are the same thing.  A
future tensor module should formalize that universal property and a generators-and-relations model.

## Design

The object map is a **parameter**, not a field (see `Gray/StrictFunctor.lean` for why).  This is
what makes `γ` statable without a single transport: the source and target 1-cells of `γ_{f,g}` are
built from strict 2-functors that agree on objects *definitionally*.

The data and the axioms are separated (`CubicalData` / `IsCubical`) so that the three-variable
definition can re-use the two-variable axioms on its three restrictions rather than restating
fifteen fields.

## Main definitions

* `CategoryTheory.Gray.CubicalData` — objects, the two families of strict 2-functors, and `γ`.
* `CategoryTheory.Gray.IsCubical` — Gurski's three axioms plus the two unit conditions on `γ`.
* `CategoryTheory.Gray.CubicalFunctor` — Proposition 5.2.2 in full.
* `CategoryTheory.Gray.CubicalData₃`, `CubicalFunctor₃` — Proposition 5.2.3, including
  `CubicalFunctor₃.hexagon`, the `abc → cba` axiom.

A future cartesian-product bridge should construct a cubical functor with `γ = 1` from a strict
2-functor on the product.  The projection witnesses below already establish consistency of the
present component axioms.

## References

* Gurski, *An Algebraic Theory of Tricategories*, Definition 5.2.1, Propositions 5.2.2, 5.2.3,
  5.2.4, Theorem 5.2.6.
-/

@[expose] public section

namespace CategoryTheory.Gray

open Bicategory

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section TwoVariable

variable (A : Type u₁) [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
variable (B : Type u₂) [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
variable (C : Type u₃) [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]

/-- The **data** of a cubical functor of two variables, in the elementary form of Gurski's
Proposition 5.2.2 (1)–(4).

* `left b : A ⥤ C` is Gurski's `F_b`, the restriction to the first variable at the object `b`;
* `right a : B ⥤ C` is Gurski's `F_a`;
* both have object map determined by `obj`, so item (3) `F_a(b) = F_b(a) = F(a,b)` holds *by
  construction* rather than as a propositional side condition;
* `γ f g` is item (4), the **interchanger**: the invertible 2-cell filling the square

```
        F a b  ──── right a |>.map g ────▶ F a b'
          │                                  │
   left b |>.map f                    left b' |>.map f
          │                                  │
          ▼                                  ▼
        F a' b ──── right a' |>.map g ───▶ F a' b'
```

Its direction is Gurski's: `(f,1)(1,g) ⇒ (1,g)(f,1)`, i.e. from the "along `B` first" composite to
the "along `A` first" composite. -/
structure CubicalData (obj : A → B → C) where
  /-- The strict 2-functor `A ⥤ C` obtained by fixing the second variable at `b`. -/
  left (b : B) : StrictFunctor A C (fun a => obj a b)
  /-- The strict 2-functor `B ⥤ C` obtained by fixing the first variable at `a`. -/
  right (a : A) : StrictFunctor B C (fun b => obj a b)
  /-- The **interchanger**. -/
  γ {a a' : A} (f : a ⟶ a') {b b' : B} (g : b ⟶ b') :
      (right a).map g ≫ (left b').map f ≅ (left b).map f ≫ (right a').map g

variable {A B C}

namespace CubicalData

variable {obj : A → B → C} (F : CubicalData A B C obj)

/-- Shorthand for the image of a 1-cell of `A`. -/
abbrev map₁ {a a' : A} (f : a ⟶ a') (b : B) : obj a b ⟶ obj a' b := (F.left b).map f

/-- Shorthand for the image of a 1-cell of `B`. -/
abbrev map₂' (a : A) {b b' : B} (g : b ⟶ b') : obj a b ⟶ obj a b' := (F.right a).map g

end CubicalData

/-- Gurski's **three axioms** for a cubical functor of two variables (Proposition 5.2.2), together
with the two unit conditions on `γ` that are part of item (4).

* `γ_id_left` / `γ_id_right` — `γ` is an identity 2-cell as soon as one of its arguments is an
  identity 1-cell.  (Both sides are then *equal* 1-cells, so the "identity" is an `eqToHom`.)
* `γ_naturality` — Gurski's first axiom, the top diagram of p. 63: `γ` is natural in both
  variables simultaneously.
* `γ_comp_left` — Gurski's second axiom, the middle diagram of p. 63: `γ` is additive in the
  `A`-variable.
* `γ_comp_right` — Gurski's third axiom, the bottom diagram of p. 63: `γ` is additive in the
  `B`-variable. -/
structure IsCubical {obj : A → B → C} (F : CubicalData A B C obj) : Prop where
  /-- `γ` is trivial on an identity in the first variable. -/
  γ_id_left {a : A} {b b' : B} (g : b ⟶ b') :
      (F.γ (𝟙 a) g).hom = eqToHom (by simp) := by cat_disch
  /-- `γ` is trivial on an identity in the second variable. -/
  γ_id_right {a a' : A} (f : a ⟶ a') (b : B) :
      (F.γ f (𝟙 b)).hom = eqToHom (by simp) := by cat_disch
  /-- **Axiom 1** — naturality of `γ` in both variables. -/
  γ_naturality {a a' : A} {f f' : a ⟶ a'} (α : f ⟶ f') {b b' : B} {g g' : b ⟶ b'} (β : g ⟶ g') :
      ((F.right a).map₂ β ▷ (F.left b').map f) ≫
          ((F.right a).map g' ◁ (F.left b').map₂ α) ≫ (F.γ f' g').hom =
        (F.γ f g).hom ≫ ((F.left b).map₂ α ▷ (F.right a').map g) ≫
          ((F.left b).map f' ◁ (F.right a').map₂ β) := by cat_disch
  /-- **Axiom 2** — `γ` is additive in the first variable. -/
  γ_comp_left {a a' a'' : A} (f : a ⟶ a') (h : a' ⟶ a'') {b b' : B} (g : b ⟶ b') :
      (F.γ (f ≫ h) g).hom =
        eqToHom (by simp) ≫ ((F.γ f g).hom ▷ (F.left b').map h) ≫
          eqToHom (Category.assoc _ _ _) ≫ ((F.left b).map f ◁ (F.γ h g).hom) ≫
          eqToHom (by simp) := by cat_disch
  /-- **Axiom 3** — `γ` is additive in the second variable. -/
  γ_comp_right {a a' : A} (f : a ⟶ a') {b b' b'' : B} (g : b ⟶ b') (k : b' ⟶ b'') :
      (F.γ f (g ≫ k)).hom =
        eqToHom (by simp) ≫ ((F.right a).map g ◁ (F.γ f k).hom) ≫
          eqToHom (Category.assoc _ _ _).symm ≫ ((F.γ f g).hom ▷ (F.right a').map k) ≫
          eqToHom (by simp) := by cat_disch

/-- A **cubical functor of two variables**, Gurski Proposition 5.2.2. -/
structure CubicalFunctor (obj : A → B → C) extends CubicalData A B C obj where
  /-- The three axioms. -/
  isCubical : IsCubical toCubicalData

end TwoVariable

/-! ## A witness

A definition nobody can instantiate is worth nothing, so we exhibit a cubical functor and prove all
five obligations.  The cheapest one is the **first projection** `A × B → A`, i.e. the cubical
functor whose `A`-family is the identity and whose `B`-family is constant.  Its forced interchanger
exercises the required `eqToHom` bookkeeping and establishes joint satisfiability, but does not test
the axioms against a nonidentity interchanger.
-/

section Witness

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
variable {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
variable {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]

/-- The constant strict 2-functor at an object `c`. -/
@[simps]
def StrictFunctor.const (c : C) : StrictFunctor B C (fun _ => c) where
  map _ := 𝟙 c
  map₂ _ := 𝟙 (𝟙 c)
  map_comp _ _ := by simp
  map₂_comp _ _ := by simp
  map₂_whiskerLeft := by intros; simp
  map₂_whiskerRight := by intros; simp

/-- The first projection, as a cubical functor `A × B → A` with forced interchanger. -/
@[simps]
def CubicalData.fst : CubicalData A B A (fun a _ => a) where
  left _ := StrictFunctor.id
  right a := StrictFunctor.const a
  γ := fun {_ _} _ {_ _} _ => eqToIso (by simp)

omit [Bicategory.Strict B] in
lemma isCubical_fst : IsCubical (CubicalData.fst (A := A) (B := B)) where
  γ_id_left := by intros; rfl
  γ_id_right := by intros; rfl
  γ_naturality := by
    intro a a' f f' α b b' g g' β
    dsimp only [CubicalData.fst, StrictFunctor.id, StrictFunctor.const]
    change
      ((𝟙 (𝟙 a)) ▷ f) ≫ (𝟙 a ◁ α) ≫
          (eqToHom (by simp) : (𝟙 a ≫ f') ⟶ (f' ≫ 𝟙 a')) =
        (eqToHom (by simp) : (𝟙 a ≫ f) ⟶ (f ≫ 𝟙 a')) ≫
          (α ▷ 𝟙 a') ≫ (f' ◁ 𝟙 (𝟙 a'))
    have hγ (u : a ⟶ a') :
        (eqToHom (by simp) : (𝟙 a ≫ u) ⟶ (u ≫ 𝟙 a')) =
          (λ_ u).hom ≫ (ρ_ u).inv := by
      rw [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]
    rw [hγ f, hγ f']
    simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
    rw [Bicategory.leftUnitor_naturality_assoc, Bicategory.rightUnitor_inv_naturality]
    exact (Category.assoc _ _ _).symm
  γ_comp_left := by
    intro a a' a'' f h b b' g
    dsimp only [CubicalData.fst, StrictFunctor.id, StrictFunctor.const]
    have hγ {x y : A} (u : x ⟶ y) :
        (eqToHom (by simp) : (𝟙 x ≫ u) ⟶ (u ≫ 𝟙 y)) =
          (λ_ u).hom ≫ (ρ_ u).inv := by
      rw [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]
    change
      (eqToHom (by simp) : (𝟙 a ≫ (f ≫ h)) ⟶ ((f ≫ h) ≫ 𝟙 a'')) =
        eqToHom (Category.assoc (𝟙 a) f h).symm ≫
          ((eqToHom (by simp) : (𝟙 a ≫ f) ⟶ (f ≫ 𝟙 a')) ▷ h) ≫
          eqToHom (Category.assoc f (𝟙 a') h) ≫
          (f ◁ (eqToHom (by simp) : (𝟙 a' ≫ h) ⟶ (h ≫ 𝟙 a''))) ≫
          eqToHom (Category.assoc f h (𝟙 a'')).symm
    rw [hγ (f ≫ h), hγ f, hγ h]
    simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, Bicategory.eqToHom_whiskerRight,
      Bicategory.whiskerLeft_eqToHom, eqToHom_trans]
  γ_comp_right := by
    intro a a' f b b' b'' g k
    dsimp only [CubicalData.fst, StrictFunctor.id, StrictFunctor.const]
    have hγ (u : a ⟶ a') :
        (eqToHom (by simp) : (𝟙 a ≫ u) ⟶ (u ≫ 𝟙 a')) =
          (λ_ u).hom ≫ (ρ_ u).inv := by
      rw [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]
    change
      (eqToHom (by simp) : (𝟙 a ≫ f) ⟶ (f ≫ 𝟙 a')) =
        (eqToHom (by simp) : (𝟙 a ≫ f) ⟶ (𝟙 a ≫ (𝟙 a ≫ f))) ≫
          (𝟙 a ◁ (eqToHom (by simp) : (𝟙 a ≫ f) ⟶ (f ≫ 𝟙 a'))) ≫
          eqToHom (Category.assoc (𝟙 a) f (𝟙 a')).symm ≫
          ((eqToHom (by simp) : (𝟙 a ≫ f) ⟶ (f ≫ 𝟙 a')) ▷ 𝟙 a') ≫
          (eqToHom (by simp) : ((f ≫ 𝟙 a') ≫ 𝟙 a') ⟶ (f ≫ 𝟙 a'))
    rw [hγ f]
    simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
      Bicategory.eqToHom_whiskerRight, eqToHom_trans]

/-- The first projection is a cubical functor. -/
def CubicalFunctor.fst : CubicalFunctor (A := A) (B := B) (C := A) (fun a _ => a) where
  __ := CubicalData.fst
  isCubical := isCubical_fst

end Witness

/-! ## Cubical functors of three variables, and the `abc → cba` hexagon

Gurski Proposition 5.2.3.  The data is three families of strict 2-functors — one for each variable,
indexed by the other two objects — and three interchangers, one for each *pair* of variables.  Each
pair, with the third variable held fixed, must be a cubical functor of two variables; and then there
is exactly one further axiom, the **hexagon**.

The hexagon compares the two ways of transporting a triple of 1-cells `(f₁, f₂, f₃)` from the order
`3, 2, 1` to the order `1, 2, 3`.  Each way applies each of the three interchangers `γ₁₂`, `γ₁₃`,
`γ₂₃` exactly once, and the two ways differ in which pair is swapped first.  This is the axiom the
proof of Gurski's Theorem 10.2.2 turns on, and it is the reason `Gray` is *not* just a product:
the interchanger is data, so its two composites must be identified by hand.

Proposition 5.2.4 then says that for `n ≥ 3` there is nothing new: a cubical functor of `n`
variables is exactly a compatible family of 3-variable ones.  So the hexagon is the *last* axiom.
-/

section ThreeVariable

variable (A₁ : Type u₁) [Bicategory.{w₁, v₁} A₁] [Bicategory.Strict A₁]
variable (A₂ : Type u₂) [Bicategory.{w₂, v₂} A₂] [Bicategory.Strict A₂]
variable (A₃ : Type u₃) [Bicategory.{w₃, v₃} A₃] [Bicategory.Strict A₃]
variable (D : Type u₄) [Bicategory.{w₄, v₄} D] [Bicategory.Strict D]

/-- The data of a cubical functor of three variables (Gurski Proposition 5.2.3). -/
structure CubicalData₃ (obj : A₁ → A₂ → A₃ → D) where
  /-- The strict 2-functor in the first variable. -/
  m₁ (x₂ : A₂) (x₃ : A₃) : StrictFunctor A₁ D (fun x₁ => obj x₁ x₂ x₃)
  /-- The strict 2-functor in the second variable. -/
  m₂ (x₁ : A₁) (x₃ : A₃) : StrictFunctor A₂ D (fun x₂ => obj x₁ x₂ x₃)
  /-- The strict 2-functor in the third variable. -/
  m₃ (x₁ : A₁) (x₂ : A₂) : StrictFunctor A₃ D (fun x₃ => obj x₁ x₂ x₃)
  /-- The interchanger for the first two variables. -/
  γ₁₂ (x₃ : A₃) {a a' : A₁} (f : a ⟶ a') {b b' : A₂} (g : b ⟶ b') :
      (m₂ a x₃).map g ≫ (m₁ b' x₃).map f ≅ (m₁ b x₃).map f ≫ (m₂ a' x₃).map g
  /-- The interchanger for the first and third variables. -/
  γ₁₃ (x₂ : A₂) {a a' : A₁} (f : a ⟶ a') {c c' : A₃} (h : c ⟶ c') :
      (m₃ a x₂).map h ≫ (m₁ x₂ c').map f ≅ (m₁ x₂ c).map f ≫ (m₃ a' x₂).map h
  /-- The interchanger for the last two variables. -/
  γ₂₃ (x₁ : A₁) {b b' : A₂} (g : b ⟶ b') {c c' : A₃} (h : c ⟶ c') :
      (m₃ x₁ b).map h ≫ (m₂ x₁ c').map g ≅ (m₂ x₁ c).map g ≫ (m₃ x₁ b').map h

variable {A₁ A₂ A₃ D}

namespace CubicalData₃

variable {obj : A₁ → A₂ → A₃ → D} (F : CubicalData₃ A₁ A₂ A₃ D obj)

/-- Restriction to the first two variables, at a fixed object of the third. -/
@[simps]
def restrict₁₂ (x₃ : A₃) : CubicalData A₁ A₂ D (fun a b => obj a b x₃) where
  left b := F.m₁ b x₃
  right a := F.m₂ a x₃
  γ := F.γ₁₂ x₃

/-- Restriction to the first and third variables, at a fixed object of the second. -/
@[simps]
def restrict₁₃ (x₂ : A₂) : CubicalData A₁ A₃ D (fun a c => obj a x₂ c) where
  left c := F.m₁ x₂ c
  right a := F.m₃ a x₂
  γ := F.γ₁₃ x₂

/-- Restriction to the last two variables, at a fixed object of the first. -/
@[simps]
def restrict₂₃ (x₁ : A₁) : CubicalData A₂ A₃ D (fun b c => obj x₁ b c) where
  left c := F.m₂ x₁ c
  right b := F.m₃ x₁ b
  γ := F.γ₂₃ x₁

/-- **The hexagon** — Gurski Proposition 5.2.3's single extra axiom, and the coherence law that
Theorem 10.2.2 turns on.

Both sides are 2-cells

```
  m₃ f₃ ≫ m₂ f₂ ≫ m₁ f₁   ⟹   m₁ f₁ ≫ m₂ f₂ ≫ m₃ f₃
```

("`abc → cba`"), and each applies `γ₁₂`, `γ₁₃` and `γ₂₃` exactly once.  The left
path first swaps variables 2 and 3 (`γ₂₃`), while the right path first swaps variables 1 and 2
(`γ₁₂`).
The `eqToHom`s are pure re-bracketing: in a strict 2-category associativity is an equality of
1-cells, but the 2-cells between them still live in types indexed by those 1-cells. -/
def Hexagon : Prop :=
  ∀ {a₁ a₁' : A₁} (f₁ : a₁ ⟶ a₁') {a₂ a₂' : A₂} (f₂ : a₂ ⟶ a₂') {a₃ a₃' : A₃} (f₃ : a₃ ⟶ a₃'),
    eqToHom (Category.assoc _ _ _).symm ≫
        ((F.γ₂₃ a₁ f₂ f₃).hom ▷ (F.m₁ a₂' a₃').map f₁) ≫
        eqToHom (Category.assoc _ _ _) ≫
        ((F.m₂ a₁ a₃).map f₂ ◁ (F.γ₁₃ a₂' f₁ f₃).hom) ≫
        eqToHom (Category.assoc _ _ _).symm ≫
        ((F.γ₁₂ a₃ f₁ f₂).hom ▷ (F.m₃ a₁' a₂').map f₃) ≫
        eqToHom (Category.assoc _ _ _) =
      ((F.m₃ a₁ a₂).map f₃ ◁ (F.γ₁₂ a₃' f₁ f₂).hom) ≫
        eqToHom (Category.assoc _ _ _).symm ≫
        ((F.γ₁₃ a₂ f₁ f₃).hom ▷ (F.m₂ a₁' a₃').map f₂) ≫
        eqToHom (Category.assoc _ _ _) ≫
        ((F.m₁ a₂ a₃).map f₁ ◁ (F.γ₂₃ a₁' f₂ f₃).hom)

end CubicalData₃

/-- A **cubical functor of three variables**, Gurski Proposition 5.2.3: three compatible
two-variable cubical functors together with the `abc → cba` hexagon. -/
structure CubicalFunctor₃ (obj : A₁ → A₂ → A₃ → D) extends CubicalData₃ A₁ A₂ A₃ D obj where
  /-- Each pair of variables, with the third fixed, is a cubical functor of two variables. -/
  isCubical₁₂ (x₃ : A₃) : IsCubical (toCubicalData₃.restrict₁₂ x₃)
  /-- Likewise for the first and third variables. -/
  isCubical₁₃ (x₂ : A₂) : IsCubical (toCubicalData₃.restrict₁₃ x₂)
  /-- Likewise for the last two variables. -/
  isCubical₂₃ (x₁ : A₁) : IsCubical (toCubicalData₃.restrict₂₃ x₁)
  /-- The `abc → cba` hexagon. -/
  hexagon : toCubicalData₃.Hexagon

/-! ### A witness for the three-variable definition

The hexagon equates a seven-factor left composite with a five-factor right composite, so it is
worth checking that the component types and rebracketings are jointly satisfiable.  The projection
`A₁ × A₂ × A₃ → A₁` supplies a witness.  All sixteen obligations are discharged: three
groups of five, plus the hexagon.  Because its interchangers are identities, this witness does not
detect an incorrect ordering or multiplicity of nontrivial interchangers. -/

section Witness₃

variable {A₁ : Type u₁} [Bicategory.{w₁, v₁} A₁] [Bicategory.Strict A₁]
variable {A₂ : Type u₂} [Bicategory.{w₂, v₂} A₂] [Bicategory.Strict A₂]
variable {A₃ : Type u₃} [Bicategory.{w₃, v₃} A₃] [Bicategory.Strict A₃]

/-- The projection to the first variable, as three-variable cubical data. -/
@[simps]
def CubicalData₃.proj : CubicalData₃ A₁ A₂ A₃ A₁ (fun a _ _ => a) where
  m₁ _ _ := StrictFunctor.id
  m₂ a _ := StrictFunctor.const a
  m₃ a _ := StrictFunctor.const a
  γ₁₂ := fun _ {_ _} _ {_ _} _ => eqToIso (by simp)
  γ₁₃ := fun _ {_ _} _ {_ _} _ => eqToIso (by simp)
  γ₂₃ := fun _ {_ _} _ {_ _} _ => eqToIso (by simp)

omit [Bicategory.Strict A₂] [Bicategory.Strict A₃] in
/-- **The hexagon is satisfiable.** -/
lemma CubicalData₃.proj_hexagon :
    (CubicalData₃.proj (A₁ := A₁) (A₂ := A₂) (A₃ := A₃)).Hexagon := by
  intro a₁ a₁' f₁ a₂ a₂' f₂ a₃ a₃' f₃
  dsimp only [CubicalData₃.Hexagon, CubicalData₃.proj, StrictFunctor.id, StrictFunctor.const]
  have hγ {x y : A₁} (u : x ⟶ y) :
      (eqToHom (by simp) : (𝟙 x ≫ u) ⟶ (u ≫ 𝟙 y)) =
        (λ_ u).hom ≫ (ρ_ u).inv := by
    rw [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]
  have h₀ (x : A₁) :
      (eqToHom (by simp) : (𝟙 x ≫ 𝟙 x) ⟶ (𝟙 x ≫ 𝟙 x)) = 𝟙 (𝟙 x ≫ 𝟙 x) := by
    simp only [eqToHom_refl]
  change
    eqToHom (Category.assoc (𝟙 a₁) (𝟙 a₁) f₁).symm ≫
        ((eqToHom (by simp) : (𝟙 a₁ ≫ 𝟙 a₁) ⟶ (𝟙 a₁ ≫ 𝟙 a₁)) ▷ f₁) ≫
        eqToHom (Category.assoc (𝟙 a₁) (𝟙 a₁) f₁) ≫
        (𝟙 a₁ ◁ (eqToHom (by simp) : (𝟙 a₁ ≫ f₁) ⟶ (f₁ ≫ 𝟙 a₁'))) ≫
        eqToHom (Category.assoc (𝟙 a₁) f₁ (𝟙 a₁')).symm ≫
        ((eqToHom (by simp) : (𝟙 a₁ ≫ f₁) ⟶ (f₁ ≫ 𝟙 a₁')) ▷ 𝟙 a₁') ≫
        eqToHom (Category.assoc f₁ (𝟙 a₁') (𝟙 a₁')) =
      (𝟙 a₁ ◁ (eqToHom (by simp) : (𝟙 a₁ ≫ f₁) ⟶ (f₁ ≫ 𝟙 a₁'))) ≫
        eqToHom (Category.assoc (𝟙 a₁) f₁ (𝟙 a₁')).symm ≫
        ((eqToHom (by simp) : (𝟙 a₁ ≫ f₁) ⟶ (f₁ ≫ 𝟙 a₁')) ▷ 𝟙 a₁') ≫
        eqToHom (Category.assoc f₁ (𝟙 a₁') (𝟙 a₁')) ≫
        (f₁ ◁ (eqToHom (by simp) : (𝟙 a₁' ≫ 𝟙 a₁') ⟶ (𝟙 a₁' ≫ 𝟙 a₁')))
  rw [hγ f₁, h₀ a₁, h₀ a₁']
  simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, Category.id_comp, Category.comp_id, eqToHom_trans]

/-- The projection is a cubical functor of three variables. -/
def CubicalFunctor₃.proj : CubicalFunctor₃ (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (D := A₁)
    (fun a _ _ => a) where
  __ := CubicalData₃.proj
  isCubical₁₂ x₃ := by
    change IsCubical (CubicalData.fst (A := A₁) (B := A₂))
    exact isCubical_fst
  isCubical₁₃ x₂ := by
    change IsCubical (CubicalData.fst (A := A₁) (B := A₃))
    exact isCubical_fst
  isCubical₂₃ x₁ := by
    have h₀ :
        (eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁)) =
          𝟙 (𝟙 x₁ ≫ 𝟙 x₁) := by
      simp only [eqToHom_refl]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b b' g
      dsimp only [CubicalData₃.restrict₂₃, CubicalData₃.proj, StrictFunctor.const]
      change
        (eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁)) =
          (eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁))
      simp only [h₀]
    · intro a a' f b
      dsimp only [CubicalData₃.restrict₂₃, CubicalData₃.proj, StrictFunctor.const]
      change
        (eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁)) =
          (eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁))
      simp only [h₀]
    · intro a a' f f' α b b' g g' β
      dsimp only [CubicalData₃.restrict₂₃, CubicalData₃.proj, StrictFunctor.const]
      change
        ((𝟙 (𝟙 x₁)) ▷ 𝟙 x₁) ≫ (𝟙 x₁ ◁ 𝟙 (𝟙 x₁)) ≫
            (eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁)) =
          (eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁)) ≫
            ((𝟙 (𝟙 x₁)) ▷ 𝟙 x₁) ≫ (𝟙 x₁ ◁ 𝟙 (𝟙 x₁))
      simp only [h₀, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
        Category.comp_id]
    · intro a a' a'' f h b b' g
      dsimp only [CubicalData₃.restrict₂₃, CubicalData₃.proj, StrictFunctor.const]
      change
        (eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁)) =
          (eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ ((𝟙 x₁ ≫ 𝟙 x₁) ≫ 𝟙 x₁)) ≫
            ((eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁)) ▷ 𝟙 x₁) ≫
            eqToHom (Category.assoc (𝟙 x₁) (𝟙 x₁) (𝟙 x₁)) ≫
            (𝟙 x₁ ◁ (eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁))) ≫
            (eqToHom (by simp) : (𝟙 x₁ ≫ (𝟙 x₁ ≫ 𝟙 x₁)) ⟶ (𝟙 x₁ ≫ 𝟙 x₁))
      simp only [h₀, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
        Category.id_comp, eqToHom_trans]
    · intro a a' f b b' b'' g k
      dsimp only [CubicalData₃.restrict₂₃, CubicalData₃.proj, StrictFunctor.const]
      change
        (eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁)) =
          (eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ (𝟙 x₁ ≫ 𝟙 x₁))) ≫
            (𝟙 x₁ ◁ (eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁))) ≫
            eqToHom (Category.assoc (𝟙 x₁) (𝟙 x₁) (𝟙 x₁)).symm ≫
            ((eqToHom (by simp) : (𝟙 x₁ ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁)) ▷ 𝟙 x₁) ≫
            (eqToHom (by simp) : ((𝟙 x₁ ≫ 𝟙 x₁) ≫ 𝟙 x₁) ⟶ (𝟙 x₁ ≫ 𝟙 x₁))
      simp only [h₀, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
        Category.id_comp, eqToHom_trans]
  hexagon := CubicalData₃.proj_hexagon

end Witness₃

end ThreeVariable

end CategoryTheory.Gray
