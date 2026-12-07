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

import MathlibExt.CategoryTheory.Bicategory.Conjugate.Prove
/-!
# Negative controls for `conjugate`

Each `#guard_msgs` block pins the exact failure message, ensuring the tactic
refuses unsupported goals rather than succeeding vacuously or weakening.
-/

open CategoryTheory Bicategory CategoryTheory.Bicategory.Conjugate

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

section Soundness

/--
error: conjugate: no rule pushes conjugation through
  𝟙 l
between the adjunctions
  adj
and
  adj'
Tag the missing atom `@[conjugate]`, or use `conjugate_nf` and finish by hand.
-/
#guard_msgs in
example {c d : B} {l : c ⟶ d} {r : d ⟶ c} (adj adj' : l ⊣ r) :
    conjugateEquiv adj adj' (𝟙 l) = 𝟙 r := by conjugate

/--
error: conjugate: no rule pushes conjugation through
  (α_ l₁ l₂ l₃).inv
between the adjunctions
  (adj₁.comp adj₂).comp adj₃
and
  adjX
Tag the missing atom `@[conjugate]`, or use `conjugate_nf` and finish by hand.
-/
#guard_msgs in
example {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    {l₂ : b ⟶ c} {r₂ : c ⟶ b} (adj₂ : l₂ ⊣ r₂)
    {l₃ : c ⟶ d} {r₃ : d ⟶ c} (adj₃ : l₃ ⊣ r₃)
    {rX : d ⟶ a} (adjX : (l₁ ≫ l₂ ≫ l₃) ⊣ rX) (Z : r₃ ≫ r₂ ≫ r₁ ⟶ rX) :
    conjugateEquiv ((adj₁.comp adj₂).comp adj₃) adjX (α_ l₁ l₂ l₃).inv = Z := by conjugate

/--
error: conjugate: the normal form is not the right-hand side of the goal:
  (conjugateEquiv adj₂ adj₂') φ ▷ r₁ = Z
Use `conjugate?` to see the normal form, or `conjugate_nf` to finish by hand.
-/
#guard_msgs in
example {a b c : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    {l₂ l₂' : b ⟶ c} {r₂ r₂' : c ⟶ b} (adj₂ : l₂ ⊣ r₂) (adj₂' : l₂' ⊣ r₂') (φ : l₂' ⟶ l₂)
    (Z : r₂ ≫ r₁ ⟶ r₂' ≫ r₁) :
    conjugateEquiv (adj₁.comp adj₂) (adj₁.comp adj₂') (l₁ ◁ φ) = Z := by conjugate

/--
error: conjugate: the normal form is not the right-hand side of the goal:
  (conjugateEquiv adj₁ adj₂) e.hom = X
Use `conjugate?` to see the normal form, or `conjugate_nf` to finish by hand.
-/
#guard_msgs in
example {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (e : l₂ ≅ l₁) (X : r₁ ⟶ r₂) : conjugateEquiv adj₁ adj₂ e.hom = X := by conjugate

end Soundness

section Boundary

/--
error: conjugate: no adjunction known for the intermediate 1-cell
  l₂'
Supply one with `conjugate [adj]`, put it in the local context, or tag its definition `@[conjugate_adj]`.
-/
#guard_msgs in
example {a b c : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    {l₂ l₂' l₂'' : b ⟶ c} {r₂ r₂'' : c ⟶ b}
    (adj₂ : l₂ ⊣ r₂) (adj₂'' : l₂'' ⊣ r₂'')
    (φ : l₂' ⟶ l₂) (ψ : l₂'' ⟶ l₂') (Z : r₂ ≫ r₁ ⟶ r₂'' ≫ r₁) :
    conjugateEquiv (adj₁.comp adj₂) (adj₁.comp adj₂'') (l₁ ◁ ψ ≫ l₁ ◁ φ) = Z := by conjugate

end Boundary

section Shape

/-- error: conjugate: the goal is not an equation -/
#guard_msgs in
example {c d : B} {l : c ⟶ d} (x : l ⟶ l) : Nonempty (x = x) := by conjugate

/--
error: conjugate: the left-hand side of the goal is not an application of `conjugateEquiv`
-/
#guard_msgs in
example {c d : B} {l : c ⟶ d} (x : l ⟶ l) : x = x := by conjugate

end Shape
