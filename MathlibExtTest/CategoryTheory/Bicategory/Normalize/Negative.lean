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
# Negative controls for `bicat_normalize`

Examples of goals that `bicat_normalize` rejects, paired with related
equations that it proves.
-/

namespace CategoryTheory.Normalize.Negative

open CategoryTheory Bicategory CategoryTheory.Normalize

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
variable {C D E : Type u} [Bicategory.{w, v} C] [Bicategory.{w, v} D]
  [Bicategory.{w, v} E]

/-! ## 1. Refusals and paired successes -/

/-- Positive: distinct generators on disjoint strands commute. -/
theorem disjoint_accept {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  bicat_normalize

-- Distinct generators must not be identified.
/--
error: bicat_normalize: no stage closed the goal. Run `normalize_audit` for the layer-by-layer stall report, or `bicat_normalize!` to get it in this message.
-/
#guard_msgs in
example {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g) : η = θ := by
  bicat_normalize

/-- Positive: endomorphisms on disjoint strands commute. -/
theorem endo_disjoint_accept {a b c : B} {f : a ⟶ b} {h : b ⟶ c}
    (η : f ⟶ f) (ι : h ⟶ h) : η ▷ h ≫ f ◁ ι = f ◁ ι ≫ η ▷ h := by
  bicat_normalize

-- Same strand endomorphisms need not commute.
/--
error: bicat_normalize: no stage closed the goal. Run `normalize_audit` for the layer-by-layer stall report, or `bicat_normalize!` to get it in this message.
-/
#guard_msgs in
example {a b : B} {f : a ⟶ b} (η θ : f ⟶ f) : η ≫ θ = θ ≫ η := by
  bicat_normalize

/-- Positive: associator coherence closes by bicategory stage. -/
theorem overlap_coherent_accept {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom ≫ (α_ f g h).inv = 𝟙 _ := by
  bicat_normalize

-- Overlapping intervals with distinct generators refuse.
/--
error: bicat_normalize: no stage closed the goal. Run `normalize_audit` for the layer-by-layer stall report, or `bicat_normalize!` to get it in this message.
-/
#guard_msgs in
example {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    (η : f ⟶ f) (θ : f ≫ g ⟶ f ≫ g) :
    η ▷ g ≫ θ = θ ≫ η ▷ g := by
  bicat_normalize

/-- Positive: iso inverse pair cancels. -/
theorem iso_cancel_accept {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    e.hom ≫ e.inv = 𝟙 f := by
  bicat_normalize

-- Conjugate must not cancel.
/--
error: bicat_normalize: no stage closed the goal. Run `normalize_audit` for the layer-by-layer stall report, or `bicat_normalize!` to get it in this message.
-/
#guard_msgs in
example {a b : B} {f g : a ⟶ b} (e : f ≅ g) (ψ : g ⟶ g) :
    e.hom ≫ ψ ≫ e.inv = 𝟙 f := by
  bicat_normalize

-- Wrong orientation.
/--
error: bicat_normalize: no stage closed the goal. Run `normalize_audit` for the layer-by-layer stall report, or `bicat_normalize!` to get it in this message.
-/
#guard_msgs in
example {a b : B} {f : a ⟶ b} (e : f ≅ f) : e.hom ≫ e.hom = 𝟙 f := by
  bicat_normalize

-- Cancel then reorder must still refuse.
/--
error: bicat_normalize: no stage closed the goal. Run `normalize_audit` for the layer-by-layer stall report, or `bicat_normalize!` to get it in this message.
-/
#guard_msgs in
example {a b : B} {f g : a ⟶ b} (e : f ≅ g) (η θ : f ⟶ f) :
    η ≫ θ ≫ e.hom ≫ e.inv = θ ≫ η := by
  bicat_normalize

-- Hypothesis invertibility invisible.
/--
error: bicat_normalize: no stage closed the goal. Run `normalize_audit` for the layer-by-layer stall report, or `bicat_normalize!` to get it in this message.
-/
#guard_msgs in
example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ f) (_h : η ≫ θ = 𝟙 f) :
    η ≫ θ = 𝟙 f := by
  bicat_normalize

/-- Positive: map₂ same iso cancels. -/
theorem map2_same_iso_accept (F : C ⥤ᵖ D) {a b : C} {s t : a ⟶ b}
    (e : s ≅ t) : F.map₂ e.hom ≫ F.map₂ e.inv = 𝟙 (F.map s) := by
  bicat_normalize

-- Different isos under same functor must not cancel.
/--
error: bicat_normalize: no stage closed the goal. Run `normalize_audit` for the layer-by-layer stall report, or `bicat_normalize!` to get it in this message.
-/
#guard_msgs in
example (F : C ⥤ᵖ D) {a b : C} {s t : a ⟶ b} (e e' : s ≅ t) :
    F.map₂ e.hom ≫ F.map₂ e'.inv = 𝟙 (F.map s) := by
  bicat_normalize

-- Arbitrary 2-cell not constraint.
/--
error: bicat_normalize: no stage closed the goal. Run `normalize_audit` for the layer-by-layer stall report, or `bicat_normalize!` to get it in this message.
-/
#guard_msgs in
example (F : C ⥤ᵖ D) {a b : C} (f : a ⟶ b) (η : F.map (𝟙 a ≫ f) ⟶ F.map f) :
    η = F.map₂ (λ_ f).hom := by
  bicat_normalize

/-! ## 2. True goals refused — completeness boundary -/

-- Defeq but not syntactic 1-cell spellings defeat chain builder.
/--
error: bicat_normalize: no stage closed the goal. Run `normalize_audit` for the layer-by-layer stall report, or `bicat_normalize!` to get it in this message.
-/
#guard_msgs in
example (F : C ⥤ᵖ D) (G : D ⥤ᵖ E) (a : C)
    {q : G.obj (F.obj a) ⟶ G.obj (F.obj a)} (e : 𝟙 (G.obj (F.obj a)) ≅ q) :
    ((F.comp G).mapId a).hom ≫ e.hom ≫ e.inv =
      G.map₂ (F.mapId a).hom ≫ (G.mapId (F.obj a)).hom := by
  bicat_normalize

/-- Positive paired: consistent spelling closes. -/
theorem comp_id_consistent_accept (F : C ⥤ᵖ D) (G : D ⥤ᵖ E) (a : C)
    {q : (F.comp G).obj a ⟶ (F.comp G).obj a} (e : 𝟙 ((F.comp G).obj a) ≅ q) :
    ((F.comp G).mapId a).hom ≫ e.hom ≫ e.inv =
      G.map₂ (F.mapId a).hom ≫ (G.mapId (F.obj a)).hom := by
  bicat_normalize

/-! ## 3. Canonicaliser controls -/

/-- Positive: canonicalize succeeds on paired constraint blocks. -/
theorem canonicalize_accept (F : C ⥤ᵖ D) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (F.mapComp f g).hom ≫ (F.mapComp f g).inv = 𝟙 (F.map (f ≫ g)) := by
  canonicalize_blocks
  bicat_normalize

-- Pure bicategory goal has no constraint block.
/--
error: canonicalize_blocks: no constraint block could be canonicalised
-/
#guard_msgs in
example {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (α_ (𝟙 a) f g).hom ≫ (λ_ (f ≫ g)).hom = (λ_ f).hom ▷ g := by
  canonicalize_blocks

-- Single sided constraint left alone.
/--
error: canonicalize_blocks: no constraint block could be canonicalised
-/
#guard_msgs in
example (F : C ⥤ᵖ D) {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
    (η : F.map (f ≫ g) ⟶ F.map f ≫ F.map g) :
    (F.mapComp f g).hom = η := by
  canonicalize_blocks

-- Unmatched constraint prefixes must not be joined through an arbitrary composed Iso.
/--
error: canonicalize_blocks: no constraint block could be canonicalised
-/
#guard_msgs in
example (F : C ⥤ᵖ D) {a b : C} (f : a ⟶ b) {p q : F.obj a ⟶ F.obj b}
    (e : F.map f ≅ p) (e' : p ≅ q) :
    F.map₂ (λ_ f).hom ≫ (e ≪≫ e').hom =
      (F.mapComp (𝟙 a) f).hom ≫ (F.mapId a).hom ▷ F.map f ≫
        𝟙 (F.obj a) ◁ (e ≪≫ e').hom ≫ (λ_ q).hom := by
  canonicalize_blocks

/-- Moving the left unitor past the same arbitrary composite Iso gives an equation
equivalent to that of `exposed_prefix_accept`, by left-unitor naturality. -/
theorem conservative_head_shift_iff (F : C ⥤ᵖ D) {a b : C} (f : a ⟶ b)
    {p q : F.obj a ⟶ F.obj b} (e : F.map f ≅ p) (e' : p ≅ q) :
    (F.map₂ (λ_ f).hom ≫ (e ≪≫ e').hom =
      (F.mapComp (𝟙 a) f).hom ≫ (F.mapId a).hom ▷ F.map f ≫
        (λ_ (F.map f)).hom ≫ (e ≪≫ e').hom) ↔
    (F.map₂ (λ_ f).hom ≫ (e ≪≫ e').hom =
      (F.mapComp (𝟙 a) f).hom ≫ (F.mapId a).hom ▷ F.map f ≫
        𝟙 (F.obj a) ◁ (e ≪≫ e').hom ≫ (λ_ q).hom) := by
  rw [← Bicategory.leftUnitor_naturality (e ≪≫ e').hom]

/-- Positive control: the unshifted equation, whose constraint prefix canonicalises. -/
theorem exposed_prefix_accept (F : C ⥤ᵖ D) {a b : C} (f : a ⟶ b)
    {p q : F.obj a ⟶ F.obj b} (e : F.map f ≅ p) (e' : p ≅ q) :
    F.map₂ (λ_ f).hom ≫ (e ≪≫ e').hom =
      (F.mapComp (𝟙 a) f).hom ≫ (F.mapId a).hom ▷ F.map f ≫
        (λ_ (F.map f)).hom ≫ (e ≪≫ e').hom := by
  canonicalize_blocks
  rfl

/-- The rejected spelling is still true; its refusal tests the absence
of a matched constraint block, not a false mathematical statement. -/
theorem shifted_true (F : C ⥤ᵖ D) {a b : C} (f : a ⟶ b)
    {p q : F.obj a ⟶ F.obj b} (e : F.map f ≅ p) (e' : p ≅ q) :
    F.map₂ (λ_ f).hom ≫ (e ≪≫ e').hom =
      (F.mapComp (𝟙 a) f).hom ≫ (F.mapId a).hom ▷ F.map f ≫
        𝟙 (F.obj a) ◁ (e ≪≫ e').hom ≫ (λ_ q).hom := by
  exact (conservative_head_shift_iff F f e e').mp (exposed_prefix_accept F f e e')

section
open Lean Meta Elab Tactic

/-- The constraint-only checked prover declines a whole candidate containing
arbitrary Iso components; canonicalizing its constraint prefix still proves
this same equation without identifying or cancelling those components. -/
example (F : C ⥤ᵖ D) {a b : C} (f : a ⟶ b) {p q : F.obj a ⟶ F.obj b}
    (e : F.map f ≅ p) (e' : p ≅ q) :
    F.map₂ (λ_ f).hom ≫ (e ≪≫ e').hom =
      (F.mapComp (𝟙 a) f).hom ≫ (F.mapId a).hom ▷ F.map f ≫
        (λ_ (F.map f)).hom ≫ (e ≪≫ e').hom := by
  run_tac
    withRelaxedTransparency <| withMainContext do
      let some (_, lhs, rhs) := (← whnfR (← getMainTarget)).eq?
        | throwError "expected an equation of 2-cells"
      unless (← kindOf rhs) == .gen do
        throwError "expected a genuine generator-bearing candidate"
      let candidate ← mkEq rhs lhs
      unless (← proveConstraintEq candidate).isNone do
        throwError "constraint-only prover unexpectedly accepted the whole candidate"
      evalTactic (← `(tactic| canonicalize_blocks; rfl))

end

end CategoryTheory.Normalize.Negative
