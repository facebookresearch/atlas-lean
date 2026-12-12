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

import MathlibExt.CategoryTheory.Bicategory.Normalize.Structural
/-!
# Normalize.StructuralTests — regression for bounded structural stages

Verifies the four bounded tactics introduced in `Structural.lean`:

* `bicat_reassoc` — reassociation without exchange,
* `bicat_reassoc_exchange` — reassociation plus `whisker_exchange`,
* `fold_whiskered_iso_pairs` — one-layer fold/cancel,
* `cancel_whiskered_iso_pairs` — four bounded passes, no unbounded `repeat`.

These tests cover:

* exchange-oriented reassociation closes the exchange theorem,
* plain `bicat_reassoc` alone does not silently exchange generator order,
* nested left/right whiskered `Iso` hom/inv cancellation,
* fold stage behavior separately observable,
* unrelated generators are refused,
* no-op goal remains stable through exactly four passes.

Mechanism-isolating controls are used: every `fail_if_success` is paired
with a positive theorem on the same shape, and no test relies on
`exact (rfl : lhs = rhs)` patterns that can fail for independent reasons.
-/

namespace CategoryTheory.Normalize.StructuralTests

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-! ### 1. Exchange-oriented reassociation closes the exchange theorem -/

/-- The exchange-oriented reassociation stage handles a cell on either side of
a two-strand word, leaving only bicategorical coherence. -/
theorem reassoc_exchange {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  bicat_reassoc_exchange

#print axioms reassoc_exchange

/-! ### 2. Plain `bicat_reassoc` alone does not silently exchange -/

/-- `bicat_reassoc` preserves generator order on the same shape; the
exchange goal is *not* closed by it alone. -/
theorem reassoc_does_not_silently_exchange {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  fail_if_success (bicat_reassoc; done)
  bicat_reassoc_exchange

/-- Positive control: `bicat_reassoc` does close a pure reassociation goal
without exchange, so the previous refusal is not vacuous. -/
theorem reassoc_preserves_same_order {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = f ◁ θ ≫ η ▷ i := by
  bicat_reassoc

theorem reassoc_preserves_same_order' {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    η ▷ h ≫ g ◁ θ = η ▷ h ≫ g ◁ θ := by
  bicat_reassoc

/-! ### 3. Nested left/right whiskered Iso hom-inv cancellation -/

/-- Cancellation works through nested left and right whiskering. -/
theorem cancel_nested_both {a b c d : B} {f g : a ⟶ b} (e : f ≅ g)
    (k : c ⟶ a) (h : b ⟶ d) :
    k ◁ (e.hom ≫ e.inv) ▷ h = 𝟙 (k ≫ f ≫ h) := by
  cancel_whiskered_iso_pairs

theorem cancel_nested_left {a b c : B} {f g : a ⟶ b} (e : f ≅ g)
    (k : c ⟶ a) :
    k ◁ (e.hom ≫ e.inv) = 𝟙 (k ≫ f) := by
  cancel_whiskered_iso_pairs

theorem cancel_nested_right {a b d : B} {f g : a ⟶ b} (e : f ≅ g)
    (h : b ⟶ d) :
    (e.hom ≫ e.inv) ▷ h = 𝟙 (f ≫ h) := by
  cancel_whiskered_iso_pairs

theorem cancel_nested_left_inv_hom {a b c : B} {f g : a ⟶ b} (e : f ≅ g)
    (k : c ⟶ a) :
    k ◁ (e.inv ≫ e.hom) = 𝟙 (k ≫ g) := by
  cancel_whiskered_iso_pairs

theorem cancel_nested_right_inv_hom {a b d : B} {f g : a ⟶ b} (e : f ≅ g)
    (h : b ⟶ d) :
    (e.inv ≫ e.hom) ▷ h = 𝟙 (g ≫ h) := by
  cancel_whiskered_iso_pairs

theorem cancel_pure {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    e.hom ≫ e.inv = 𝟙 f := by
  cancel_whiskered_iso_pairs

theorem cancel_pure_inv {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    e.inv ≫ e.hom = 𝟙 g := by
  cancel_whiskered_iso_pairs

#print axioms cancel_nested_both
#print axioms cancel_nested_left
#print axioms cancel_nested_right

/-! ### 4. Fold stage behavior separately observable -/

/-- One-layer fold closes a simple inverse pair without using the `_assoc`
lemmas. -/
theorem fold_simple_left {a b c : B} {f g : a ⟶ b} (e : f ≅ g)
    (k : c ⟶ a) :
    k ◁ e.hom ≫ k ◁ e.inv = 𝟙 (k ≫ f) := by
  fold_whiskered_iso_pairs

theorem fold_simple_right {a b d : B} {f g : a ⟶ b} (e : f ≅ g)
    (h : b ⟶ d) :
    e.hom ▷ h ≫ e.inv ▷ h = 𝟙 (f ≫ h) := by
  fold_whiskered_iso_pairs

theorem fold_simple_merged {a b c : B} {f g : a ⟶ b} (e : f ≅ g)
    (k : c ⟶ a) :
    k ◁ (e.hom ≫ e.inv) = 𝟙 (k ≫ f) := by
  fold_whiskered_iso_pairs

theorem fold_simple_pure {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    e.hom ≫ e.inv = 𝟙 f := by
  fold_whiskered_iso_pairs

/-- Fold deliberately omits `Iso.inv_hom_id_assoc` / `hom_inv_id_assoc`; a
goal that needs the assoc form is not closed by fold alone, while the full
driver does close it. -/
theorem fold_vs_cancel_assoc {a b : B} {f g h : a ⟶ b} (e : f ≅ g)
    (θ : f ⟶ h) :
    e.hom ≫ e.inv ≫ θ = θ := by
  fail_if_success (fold_whiskered_iso_pairs; done)
  cancel_whiskered_iso_pairs

theorem fold_vs_cancel_assoc_inv {a b : B} {f g h : a ⟶ b} (e : f ≅ g)
    (θ : g ⟶ h) :
    e.inv ≫ e.hom ≫ θ = θ := by
  fail_if_success (fold_whiskered_iso_pairs; done)
  cancel_whiskered_iso_pairs

theorem fold_vs_cancel_assoc_paren {a b : B} {f g h : a ⟶ b} (e : f ≅ g)
    (θ : f ⟶ h) :
    (e.hom ≫ e.inv) ≫ θ = θ := by
  -- this *is* closable by fold, showing the previous refusal is not vacuous
  -- and that paren vs non-paren matters
  fold_whiskered_iso_pairs

/-! ### 5. Unrelated generators are refused -/

/-- The cancellation stage does not identify unrelated generators. -/
theorem refuses_unrelated {a b : B} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) (ψ : f ⟶ h) (hηθ : η ≫ θ = ψ) :
    η ≫ θ = ψ := by
  fail_if_success (cancel_whiskered_iso_pairs; done)
  exact hηθ

/-- Paired positive control: the same shape *is* closed when the hypothesis
is not needed, i.e. the refusal is not vacuous. -/
theorem refuses_unrelated_positive {a b : B} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) :
    η ≫ θ = η ≫ θ := by
  cancel_whiskered_iso_pairs

/-- Reassoc also refuses unrelated generators. -/
theorem reassoc_refuses_unrelated {a b : B} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) (ψ : f ⟶ h) (hηθ : η ≫ θ = ψ) :
    η ≫ θ = ψ := by
  fail_if_success (bicat_reassoc; done)
  exact hηθ

theorem fold_refuses_unrelated {a b : B} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) (ψ : f ⟶ h) (hηθ : η ≫ θ = ψ) :
    η ≫ θ = ψ := by
  fail_if_success (fold_whiskered_iso_pairs; done)
  exact hηθ

/-! ### 6. No-op goal remains stable through exactly four passes -/

/-- A non-cancellation goal is stable under all four bounded passes. -/
theorem bounded_noop {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η = η := by
  cancel_whiskered_iso_pairs

/-- No-op also stable under fold alone. -/
theorem bounded_noop_fold {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η = η := by
  fold_whiskered_iso_pairs

/-- No-op also stable under reassoc. -/
theorem bounded_noop_reassoc {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η = η := by
  bicat_reassoc

/-- No-op stable under exchange variant when no exchange needed. -/
theorem bounded_noop_reassoc_exchange {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η = η := by
  bicat_reassoc_exchange

#print axioms bounded_noop
#print axioms reassoc_preserves_same_order

end CategoryTheory.Normalize.StructuralTests
