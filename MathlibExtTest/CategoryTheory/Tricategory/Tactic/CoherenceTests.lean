/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
import MathlibExt.CategoryTheory.Tricategory.Tactic.Coherence
import MathlibExt.CategoryTheory.Tricategory.Basic

/-!
# Tests for `⊗≫₃`

Positive coverage for hom-bicategory shapes and `comp'` constraints,
negative controls for boundary, and five representative axiom budget pins.
-/

namespace CategoryTheory.TricatCohTests

open CategoryTheory Bicategory
open TricategoryStruct TricategoryData TricategoryCells
open scoped CategoryTheory.Tricat

universe x w v u

set_option linter.style.whitespace false

/-! ## Axiom budget -/

/-- info: 'CategoryTheory.Tricat.Coh.rfl'' does not depend on any axioms -/
#guard_msgs in #print axioms Tricat.Coh.rfl'

/-- info: 'CategoryTheory.tricategoricalComp' depends on axioms: [propext] -/
#guard_msgs in #print axioms tricategoricalComp

/-- info: 'CategoryTheory.TricategoricalCoherence.tensorComp' depends on axioms: [propext] -/
#guard_msgs in #print axioms TricategoricalCoherence.tensorComp

/--
info: 'CategoryTheory.TricategoricalCoherence.whiskerLeftComp'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms TricategoricalCoherence.whiskerLeftComp'

/-- info: 'CategoryTheory.BicategoricalCoherence.assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BicategoricalCoherence.assoc

/-! ## Positive: hom-bicategory shapes -/

section PositiveStruct

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B] {a b c : B}

example {f g : a ⟶ b} (η : f ⟶ g) : (𝟙 f ≫ η) ≫ 𝟙 g ⟶ η := 𝟙 _ ⊗≫₃ 𝟙 _

example {f g : a ⟶ b} (η θ : f ⟶ g) [TricategoricalCoherence η θ] :
    (𝟙 f ≫ η) ⟶ θ := 𝟙 _ ⊗≫₃ 𝟙 _

example {f g : a ⟶ b} (η θ : f ⟶ g) [TricategoricalCoherence η θ] :
    η ⟶ (θ ≫ 𝟙 g) := 𝟙 _ ⊗≫₃ 𝟙 _

/-! ## Positive: left/right identity of `comp'` -/

example (f : a ⟶ b) (g : b ⟶ c) : f ◁ₜ 𝟙 g ⟶ 𝟙 (f ≫ g) := 𝟙 _ ⊗≫₃ 𝟙 _

example (f : a ⟶ b) (g : b ⟶ c) : 𝟙 (f ≫ g) ⟶ 𝟙 f ▷ₜ g := 𝟙 _ ⊗≫₃ 𝟙 _

/-! ## Positive: left/right composition -/

example (f : a ⟶ b) {g h k : b ⟶ c} (u : g ⟶ h) (v : h ⟶ k) :
    f ◁ₜ (u ≫ v) ⟶ (f ◁ₜ u) ≫ (f ◁ₜ v) := 𝟙 _ ⊗≫₃ 𝟙 _

example {f g k : a ⟶ b} (u : f ⟶ g) (v : g ⟶ k) (h : b ⟶ c) :
    (u ≫ v) ▷ₜ h ⟶ (u ▷ₜ h) ≫ (v ▷ₜ h) := 𝟙 _ ⊗≫₃ 𝟙 _

/-! ## Positive: tensor composition -/

example {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c}
    (u : f ⟶ f') (u' : f' ⟶ f'') (v : g ⟶ g') (v' : g' ⟶ g'') :
    (u ≫ u') ⊗ₜ (v ≫ v') ⟶ (u ⊗ₜ v) ≫ (u' ⊗ₜ v') := 𝟙 _ ⊗≫₃ 𝟙 _

example {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c}
    (u : f ⟶ f') (u' : f' ⟶ f'') (v : g ⟶ g') (v' : g' ⟶ g'') :
    (u ⊗ₜ v) ≫ (u' ⊗ₜ v') ⟶ (u ≫ u') ⊗ₜ (v ≫ v') := 𝟙 _ ⊗≫₃ 𝟙 _

end PositiveStruct

/-! ## Positive: real Basic pasting shapes -/

section PositiveCells

variable {B : Type u} [TricategoryCells.{x, w, v, u} B] {a b c d e z : B}

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    (f ◁ₜ (α_ₜ g h i ▷ₜ j)) ≫ (f ◁ₜ α_ₜ g (h ≫ i) j) ≫ (f ◁ₜ (g ◁ₜ α_ₜ h i j)) ≅
      (f ◁ₜ α_ₜ (g ≫ h) i j) ≫ (f ◁ₜ α_ₜ g h (i ≫ j)) :=
  Tricat.Coh.rfl' _ ≪⊗≫₃ whiskerLeftIso₃' f (pentagonator g h i j) ≪⊗≫₃ Tricat.Coh.rfl' _

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((rUnit₂Inv f ▷ₜ g) ▷ₜ h) ≫ (α_ₜ f (𝟙 b) g ▷ₜ h) ≫ ((f ◁ₜ lUnit₂ g) ▷ₜ h) ≅
      𝟙 ((f ≫ g) ≫ h) :=
  Tricat.Coh.rfl' _ ≪⊗≫₃ whiskerRightIso₃' (unitor f g) h ≪⊗≫₃ Tricat.Coh.rfl' _

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    f ◁ₜ (lUnit₂ g ▷ₜ h) ≅ (f ◁ₜ α_ₜ (𝟙 b) g h) ≫ (f ◁ₜ lUnit₂ (g ≫ h)) :=
  Tricat.Coh.rfl' _ ≪⊗≫₃ whiskerLeftIso₃' f (leftUnitorComp g h) ≪⊗≫₃ Tricat.Coh.rfl' _

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (f ◁ₜ rUnit₂Inv g) ▷ₜ h ≅ (rUnit₂Inv (f ≫ g) ▷ₜ h) ≫ (α_ₜ f g (𝟙 c) ▷ₜ h) :=
  Tricat.Coh.rfl' _ ≪⊗≫₃ whiskerRightIso₃' (rightUnitorComp f g) h ≪⊗≫₃ Tricat.Coh.rfl' _

example {f g : a ⟶ b} {η θ ι : f ⟶ g} (Γ : η ⟶ θ) (Δ : θ ⟶ ι) : Γ ⊗≫₃ Δ = Γ ≫ Δ := by simp

end PositiveCells

/-! ## Negative controls -/

section Negative

variable {B : Type u} [TricategoryCells.{x, w, v, u} B] {a b c d : B}

/-- error: failed to synthesize instance of type class
  TricategoricalCoherence (λ_ₜ f ≫ lUnit₂Inv f) (𝟙 (𝟙 a ≫ f))

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (error) in
example (f : a ⟶ b) : lUnit₂ f ≫ lUnit₂Inv f ⟶ 𝟙 (𝟙 a ≫ f) := 𝟙 _ ⊗≫₃ 𝟙 _

/-- error: failed to synthesize instance of type class
  TricategoricalCoherence (u ▷ₜ g ≫ f' ◁ₜ v) (f ◁ₜ v ≫ u ▷ₜ g')

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (error) in
example {f f' : a ⟶ b} {g g' : b ⟶ c} (u : f ⟶ f') (v : g ⟶ g') :
    (u ▷ₜ g) ≫ (f' ◁ₜ v) ⟶ (f ◁ₜ v) ≫ (u ▷ₜ g') := 𝟙 _ ⊗≫₃ 𝟙 _

/-- error: failed to synthesize instance of type class
  TricategoricalCoherence (η ▷ₜ g ▷ₜ h ≫ α_ₜ f' g h) (α_ₜ f g h ≫ η ▷ₜ (g ≫ h))

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (error) in
example {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    ((η ▷ₜ g) ▷ₜ h) ≫ α_ₜ f' g h ⟶ α_ₜ f g h ≫ (η ▷ₜ (g ≫ h)) := 𝟙 _ ⊗≫₃ 𝟙 _

end Negative

end CategoryTheory.TricatCohTests
