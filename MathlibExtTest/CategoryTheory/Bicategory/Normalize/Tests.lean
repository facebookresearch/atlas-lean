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

import MathlibExt.CategoryTheory.Bicategory.Normalize.Prove
/-!
# Normalize.Tests — regression for staged driver `bicat_normalize`

Positive controls that the staged driver closes each layer alone and in
combination, and a negative control pinning the constant failure message.

Coverage:

* coherence-only delegation to `bicategory`,
* interchange delegation,
* whiskered inverse-pair cancellation,
* pseudofunctor coherence delegation,
* two mixed goals needing staged composition,
* one `⊗≫` chain regression,
* negative control with stable diagnostic.
-/

namespace CategoryTheory.Normalize.Tests

open CategoryTheory Bicategory CategoryTheory.Normalize

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
variable {C D E : Type u} [Bicategory.{w, v} C] [Bicategory.{w, v} D]
  [Bicategory.{w, v} E]

set_option linter.unusedVariables false

/-! ### 1. Coherence-only delegation -/

theorem coherence_triangle {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (α_ (𝟙 a) f g).hom ≫ (λ_ (f ≫ g)).hom = (λ_ f).hom ▷ g := by
  bicat_normalize

#print axioms coherence_triangle

/-! ### 2. Interchange delegation -/

theorem interchange_exchange {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  bicat_normalize

#print axioms interchange_exchange

/-! ### 3. Whiskered inverse-pair cancellation -/

theorem whiskered_cancel {a b c d : B} {f g : a ⟶ b} (e : f ≅ g)
    (k : c ⟶ a) (h : b ⟶ d) :
    k ◁ (e.hom ≫ e.inv) ▷ h = 𝟙 (k ≫ f ≫ h) := by
  bicat_normalize

#print axioms whiskered_cancel

/-! ### 4. Pseudofunctor coherence delegation -/

theorem functor_left_unitor (F : C ⥤ᵖ D) {a b : C} (f : a ⟶ b) :
    F.map₂ (λ_ f).hom =
      (F.mapComp (𝟙 a) f).hom ≫ (F.mapId a).hom ▷ F.map f ≫
        (λ_ (F.map f)).hom := by
  bicat_normalize

#print axioms functor_left_unitor

/-! ### 5. Mixed goals requiring staged composition

The first mixes inverse cancellation with functor coherence. Neither
`bicategory`, `functor_coherence` nor `interchange` alone closes it:
`bicategory` ignores the `e` pair, `functor_coherence` refuses non-constraint
generators, `interchange` counts functor constraint maps as generators.
-/

theorem mixed_cancel_functor (F : C ⥤ᵖ D) {a b : C} (f : a ⟶ b)
    {p : F.obj a ⟶ F.obj b} (e : F.map f ≅ p) :
    F.map₂ (λ_ f).hom ≫ e.hom ≫ e.inv =
      (F.mapComp (𝟙 a) f).hom ≫ (F.mapId a).hom ▷ F.map f ≫
        (λ_ (F.map f)).hom := by
  bicat_normalize

#print axioms mixed_cancel_functor

/-- Second mixed goal: interchange across a functor constraint block.
Needs coherence-for-functors to identify the block and interchange to
transpose it past `θ`. No single stage suffices. -/
theorem mixed_interchange_functor (F : C ⥤ᵖ D) {a b : C} (f : a ⟶ b)
    {z : D} (u v : F.obj b ⟶ z) (θ : u ⟶ v) :
    F.map₂ (λ_ f).hom ▷ u ≫ F.map f ◁ θ =
      F.map (𝟙 a ≫ f) ◁ θ ≫
        ((F.mapComp (𝟙 a) f).hom ≫ (F.mapId a).hom ▷ F.map f ≫
          (λ_ (F.map f)).hom) ▷ v := by
  bicat_normalize

#print axioms mixed_interchange_functor

/-! ### 6. `⊗≫` chain regression -/

theorem otimes_coherence {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (k : b ⟶ c) :
    𝟙 (f ≫ k) ⊗≫ η ▷ k ⊗≫ 𝟙 (g ≫ k) = η ▷ k := by
  bicat_normalize

#print axioms otimes_coherence

/-! ### 7. Negative control — stable diagnostic -/

/--
error: bicat_normalize: no stage closed the goal. Run `normalize_audit` for the layer-by-layer stall report, or `bicat_normalize!` to get it in this message.
-/
#guard_msgs in
example {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g) : η = θ := by
  bicat_normalize

end CategoryTheory.Normalize.Tests
