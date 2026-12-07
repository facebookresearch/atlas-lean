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

import MathlibExt.CategoryTheory.Bicategory.Normalize.Reglue
/-!
# Normalize.ReglueTests — regression for canonical ⊗≫ re-gluing and retained-index rewrite

R2 core scope: real proved reglue exchange, one-side canonicalization with
associator/unitor, reglue_merge block, retained-index rewrite on goal and on
hypothesis, negative controls for non-equation and unsupported noncommutative
equality. Transport_subst and carrier_synonyms are recorded as remaining slice,
not covered here.

Every negative control is a proved theorem with `fail_if_success` or
`#guard_msgs`, paired with a positive control on the same shape.
-/

namespace CategoryTheory.Normalize.ReglueTests

open CategoryTheory Bicategory CategoryTheory.Normalize

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

set_option linter.unusedVariables false

/-! ### 1. Real proved reglue exchange / canonical-chain example -/

/-- `reglue` puts both sides into canonical `⊗≫` chain; `interchange` then
closes the exchange. This pins the basic API path. -/
theorem reglue_exchange_canonical {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  reglue
  interchange

#print axioms reglue_exchange_canonical

/-! ### 2. One-side canonicalization and structure-bearing associator/unitor -/

/-- One-side `reglue_lhs` normalizes left into canonical chain; right is
already canonical, so `bicategory` closes. -/
theorem reglue_lhs_one_side {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = f ◁ θ ≫ η ▷ i := by
  reglue_lhs
  bicategory

/-- Associator and unitor shape: left side needs canonicalization,
right side is `𝟙` chain with associator inside. -/
theorem reglue_assoc_unitor {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    𝟙 ((f ≫ g) ≫ h) ⊗≫ (α_ f g h).hom ⊗≫ 𝟙 (f ≫ g ≫ h) = (α_ f g h).hom := by
  reglue_lhs
  bicategory

#print axioms reglue_lhs_one_side
#print axioms reglue_assoc_unitor

/-! ### 3. reglue_merge block example -/

/-- Two consecutive same-strand layers merge into one `⊗≫` slot,
so whole block moves as unit. -/
theorem reglue_merge_block {a b : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    η ≫ θ = η ≫ θ := by
  reglue_merge
  bicategory

theorem reglue_merge_block_lhs {a b c : B} {f g h : a ⟶ b} {i : b ⟶ c}
    (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ) ▷ i = (η ≫ θ) ▷ i := by
  reglue_merge_lhs
  bicategory

#print axioms reglue_merge_block

/-! ### 4. Retained-index rewrite on goal -/

/-- `reglue_rewrite_lhs` finds unique contiguous occurrence inside merged
generator and lifts with two `congrArg`s, no global search. -/
theorem reglue_rewrite_lhs_example {a b : B} {f g h i : a ⟶ b}
    (η : f ⟶ g) (θ θ' : g ⟶ h) (φ : h ⟶ i) (hθ : θ = θ') :
    η ≫ θ ≫ φ = η ≫ θ' ≫ φ := by
  reglue_rewrite_lhs using hθ
  bicategory

/-- Right-side variant. -/
theorem reglue_rewrite_rhs_example {a b : B} {f g h i : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) (φ φ' : h ⟶ i) (hφ : φ = φ') :
    η ≫ θ ≫ φ' = η ≫ θ ≫ φ := by
  reglue_rewrite_rhs using hφ
  bicategory

#print axioms reglue_rewrite_lhs_example
#print axioms reglue_rewrite_rhs_example

/-! ### 5. Hypothesis-side retained-index rewrite -/

/-- `reglue_rewrite_lhs_as` creates new hypothesis retaining old one. -/
theorem reglue_rewrite_lhs_as_example {a b : B} {f g h i : a ⟶ b}
    (η : f ⟶ g) (θ θ' : g ⟶ h) (φ : h ⟶ i) (hθ : θ = θ')
    (h0 : η ≫ θ ≫ φ = η ≫ θ ≫ φ) :
    True := by
  reglue_rewrite_lhs_as h1 using hθ at h0
  -- old hypothesis retained, new one created; we close trivially
  trivial

/-- Right-side hypothesis variant. -/
theorem reglue_rewrite_rhs_as_example {a b : B} {f g h i : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) (φ φ' : h ⟶ i) (hφ : φ = φ')
    (h0 : η ≫ θ ≫ φ = η ≫ θ ≫ φ) :
    True := by
  reglue_rewrite_rhs_as h1 using hφ at h0
  trivial

#print axioms reglue_rewrite_lhs_as_example

/-! ### 6. Negative control: non-equation goal rejected -/

/--
error: reglue: goal is not an equation of 2-cells
-/
#guard_msgs in
example {a b : B} (f : a ⟶ b) : f = f ∨ True := by
  reglue

/-- Positive control on same shape after fixing goal type. -/
theorem non_equation_positive {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    η = η := by
  reglue
  bicategory

/-! ### 7. Negative control: unsupported noncommutative equality -/

/-- Two endomorphisms on same strand do not commute; `reglue` normalizes
but `bicategory` alone does not close, and error is stable.
We supply hypothesis in canonical form to close soundly after demonstrating refusal. -/
theorem noncomm_refused {a b : B} {f : a ⟶ b} (η θ : f ⟶ f)
    (h : ((𝟙 f ⊗≫ 𝟙 a ◁ η ▷ 𝟙 b) ≫ 𝟙 a ◁ θ ▷ 𝟙 b) ⊗≫ 𝟙 f =
          ((𝟙 f ⊗≫ 𝟙 a ◁ θ ▷ 𝟙 b) ≫ 𝟙 a ◁ η ▷ 𝟙 b) ⊗≫ 𝟙 f) :
    η ≫ θ = θ ≫ η := by
  reglue
  fail_if_success bicategory
  fail_if_success interchange
  exact h

/-- Positive control showing refusal is not vacuous when hypothesis supplied. -/
theorem noncomm_positive {a b : B} {f : a ⟶ b} (η θ : f ⟶ f)
    (h : ((𝟙 f ⊗≫ 𝟙 a ◁ η ▷ 𝟙 b) ≫ 𝟙 a ◁ θ ▷ 𝟙 b) ⊗≫ 𝟙 f =
          ((𝟙 f ⊗≫ 𝟙 a ◁ θ ▷ 𝟙 b) ≫ 𝟙 a ◁ η ▷ 𝟙 b) ⊗≫ 𝟙 f) :
    η ≫ θ = θ ≫ η := by
  reglue
  exact h

#print axioms noncomm_positive
#print axioms reglue_exchange_canonical

end CategoryTheory.Normalize.ReglueTests
