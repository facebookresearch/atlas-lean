/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.CategoryTheory.Bicategory.Interchange.Fast
import MathlibExt.CategoryTheory.Bicategory.Normalize.Blocks
import MathlibExt.CategoryTheory.Bicategory.Normalize.Audit
import MathlibExt.CategoryTheory.Bicategory.Normalize.Reglue
import MathlibExtTest.CategoryTheory.Bicategory.Normalize.ReglueTests

/-!
# Complete functional block, audit, and re-gluing clients

The complete original ReglueTests is imported. The full profiling program
and its original tests form the separate child cut. These clients exercise
the actual interchange engine, monoidal constraint frames, retained
hypotheses, ambiguous-occurrence refusal, original category dictionaries,
and read-only diagnostics. No timing or global confluence is asserted.
-/

namespace MathlibExtTest.CategoryTheory.Bicategory.Normalize.BlocksAuditReglueImportIntegrity

open CategoryTheory Bicategory
open Lean Meta Elab Tactic

universe w v u wC vC uC vH uH
variable {B : Type u} [Bicategory.{w, v} B]

example {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange'

-- Identical generators on distinct strands still have distinct positions.
example {a : B} (f : a ⟶ a) (η : f ⟶ f) :
    f ◁ η ≫ η ▷ f = η ▷ f ≫ f ◁ η := by
  interchange'

example {a b c : B} {f g : a ⟶ b} {h h' : b ⟶ c}
    (e : f ≅ g) (θ : h ⟶ h') :
    e.hom ▷ h ≫ g ◁ θ ≫ e.inv ▷ h' = f ◁ θ := by
  interchange'

example {C : Type uC} [Bicategory.{wC, vC} C] (F : B ⥤ᵖ C)
    {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    F.map₂ e.hom ≫ F.map₂ e.inv = 𝟙 (F.map f) := by
  interchange'

-- A same-strand commutation needs its actual supplied equation.
example {a b : B} {f : a ⟶ b} (η θ : f ⟶ f)
    (h : η ≫ θ = θ ≫ η) : η ≫ θ = θ ≫ η := by
  fail_if_success interchange'
  exact h

section UniformFunctor
variable {C : Type u} [Bicategory.{w, v} C] (F : B ⥤ᵖ C)

example {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (F.mapComp f g).hom ≫ (F.mapComp f g).inv = 𝟙 (F.map f ≫ F.map g) := by
  canonicalize_blocks
  bicategory

example (a : B) :
    (F.mapId a).hom ≫ (F.mapId a).inv = 𝟙 (F.obj a) := by
  canonicalize_blocks
  bicategory

end UniformFunctor

example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η = η := by
  fail_if_success canonicalize_blocks
  rfl

-- A contiguous two-factor replacement is lifted through the entire third factor.
example {a b : B} {f g h i : a ⟶ b}
    (η η' : f ⟶ g) (θ θ' : g ⟶ h) (φ : h ⟶ i)
    (hpre : η ≫ θ = η' ≫ θ') :
    η ≫ θ ≫ φ = η' ≫ θ' ≫ φ := by
  reglue_rewrite_lhs using hpre
  bicategory

-- The original and the rewritten hypothesis both remain usable.
example {a b : B} {f g h i : a ⟶ b}
    (η : f ⟶ g) (θ θ' : g ⟶ h) (φ : h ⟶ i) (ψ : f ⟶ i)
    (hθ : θ = θ') (h0 : η ≫ θ ≫ φ = ψ) :
    (η ≫ θ ≫ φ = ψ) ∧ (η ≫ θ' ≫ φ = ψ) := by
  reglue_rewrite_lhs_as h1 using hθ at h0
  constructor
  · exact h0
  · reglue_merge_lhs
    simpa only [Category.assoc] using h1

example {a b : B} {f g h i : a ⟶ b}
    (η : f ⟶ g) (θ θ' : g ⟶ h) (φ : h ⟶ i) (ψ : f ⟶ i)
    (hθ : θ = θ') (h0 : ψ = η ≫ θ ≫ φ) :
    (ψ = η ≫ θ ≫ φ) ∧ (ψ = η ≫ θ' ≫ φ) := by
  reglue_rewrite_rhs_as h1 using hθ at h0
  constructor
  · exact h0
  · reglue_merge_rhs
    simpa only [Category.assoc] using h1

example {a b : B} {f : a ⟶ b} (η η' : f ⟶ f) (hη : η = η') :
    η ≫ η = η' ≫ η' := by
  fail_if_success reglue_rewrite_lhs using hη
  rw [hη]

-- A generator census is data, not a proof of its equation.
example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η = η := by
  run_tac
    let goal ← getMainGoal
    let some (_, lhs, _) := (← whnfR (← goal.getType)).eq? |
      throwError "functional client: expected equation"
    unless (← CategoryTheory.Normalize.kindOf lhs) == .gen do
      throwError "functional client: an arbitrary generator was classified as a constraint"
    unless (← CategoryTheory.Normalize.census lhs) == (0, 0, 1) do
      throwError "functional client: generator census lost its input"
  rfl

example {a b : B} (f : a ⟶ b) : (λ_ f).hom = (λ_ f).hom := by
  run_tac
    let some (_, lhs, _) := (← whnfR (← (← getMainGoal).getType)).eq? |
      throwError "functional client: expected equation"
    unless (← CategoryTheory.Normalize.kindOf lhs) == .bicat do
      throwError "functional client: the original unitor was not structural"
  rfl

-- Classification retains independently typed source and destination bicategories.
example {C : Type uC} [Bicategory.{wC, vC} C] (F : B ⥤ᵖ C)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (F.mapComp f g).hom = (F.mapComp f g).hom := by
  run_tac
    let some (_, lhs, _) := (← whnfR (← (← getMainGoal).getType)).eq? |
      throwError "functional client: expected equation"
    unless (← CategoryTheory.Normalize.kindOf lhs) == .functor do
      throwError "functional client: the compositor was not a functor constraint"
  rfl

-- A second instance is in scope; rebuilding must still use the term's own dictionary.
example (H : Type uH) (qA qB : CategoryStruct.{vH} H) {X Y Z : H}
    (p : @Quiver.Hom H (@CategoryStruct.toQuiver H qA) X Y)
    (q : @Quiver.Hom H (@CategoryStruct.toQuiver H qA) Y Z) :
    @CategoryStruct.comp H qA X Y Z p q = @CategoryStruct.comp H qA X Y Z p q := by
  letI : CategoryStruct.{vH} H := qB
  run_tac
    let some (_, lhs, _) := (← whnfR (← (← getMainGoal).getType)).eq? |
      throwError "functional client: expected equation"
    let cd ← CategoryTheory.Normalize.catDataOfCell lhs
    let rebuilt ← CategoryTheory.Normalize.nestComp cd
      (CategoryTheory.Normalize.flattenSpine lhs)
    unless rebuilt == lhs do
      throwError "functional client: rebuilding changed the original category dictionary"
  rfl

example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η = η := by
  run_tac
    let before := (← getOptions).getBool `backward.isDefEq.respectTransparency true
    CategoryTheory.Normalize.withRelaxedTransparency do
      unless !((← getOptions).getBool `backward.isDefEq.respectTransparency true) do
        throwError "functional client: scoped transparency was not applied"
    unless (← getOptions).getBool `backward.isDefEq.respectTransparency true == before do
      throwError "functional client: scoped transparency leaked"
  rfl

example {a b : B} {f : a ⟶ b} (η θ : f ⟶ f) (h : η = θ) : η = θ := by
  run_tac
    let goal ← getMainGoal
    let target ← goal.getType
    let proof ← CategoryTheory.Normalize.byTactic (← `(tactic| rfl)) target
    unless proof.isNone do
      throwError "functional client: rfl supplied a proof for unrelated generators"
    unless !(← goal.isAssigned) do
      throwError "functional client: failed synthetic proof assigned the actual goal"
  exact h

example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η = η := by
  run_tac
    let goal ← getMainGoal
    let target ← goal.getType
    evalTactic (← `(tactic| normalize_layers))
    let report ← CategoryTheory.Normalize.auditReport
    let text ← report.toString
    unless (text.splitOn "WHAT THIS GOAL NEEDS").length > 1 do
      throwError "functional client: full diagnostic report was truncated"
    evalTactic (← `(tactic| carrier_synonyms))
    unless (← getMainGoal) == goal && (← goal.getType) == target do
      throwError "functional client: read-only diagnostics changed the original goal"
  rfl

private def CarrierA : Type := Nat
private def CarrierB : Type := Nat
private def FamilyA (_ : CarrierA) : Type := PUnit

-- The detector reports a condition; this self-equation still proves by rfl.
example (x : CarrierB) : FamilyA x = FamilyA x := by
  run_tac
    let some (_, lhs, _) := (← whnfR (← (← getMainGoal).getType)).eq? |
      throwError "functional client: expected equation"
    let hits ← CategoryTheory.Normalize.poisonedApps lhs
    unless hits.any (fun h => h.idx == 0) do
      throwError "functional client: carrier-synonym argument condition was missed"
  rfl


/- Component-sensitive wrapper probes use actual bundled Iso components. -/
private meta def checkWrapperKind (expected : CategoryTheory.Normalize.Kind) : TacticM Unit := do
  let some (_, lhs, _) := (← whnfR (← (← getMainGoal).getType)).eq? |
    throwError "functional client: expected wrapper equation"
  unless (← CategoryTheory.Normalize.kindOf lhs) == expected do
    throwError "functional client: Iso wrapper discarded its component kind"

example {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    e.symm.hom = e.symm.hom := by
  run_tac checkWrapperKind .gen
  rfl

example {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    e.symm.inv = e.symm.inv := by
  run_tac checkWrapperKind .gen
  rfl

example {a b : B} {f g h : a ⟶ b} (e : f ≅ g) (d : g ≅ h) :
    (e ≪≫ d).hom = (e ≪≫ d).hom := by
  run_tac checkWrapperKind .gen
  rfl

example {a b : B} {f g h : a ⟶ b} (e : f ≅ g) (d : g ≅ h) :
    (e ≪≫ d).inv = (e ≪≫ d).inv := by
  run_tac checkWrapperKind .gen
  rfl

example {a b c : B} (l : a ⟶ b) {f g : b ⟶ c} (e : f ≅ g) :
    (whiskerLeftIso l e).hom = (whiskerLeftIso l e).hom := by
  run_tac checkWrapperKind .gen
  rfl

example {a b c : B} (l : a ⟶ b) {f g : b ⟶ c} (e : f ≅ g) :
    (whiskerLeftIso l e).inv = (whiskerLeftIso l e).inv := by
  run_tac checkWrapperKind .gen
  rfl

example {a b c : B} {f g : a ⟶ b} (e : f ≅ g) (r : b ⟶ c) :
    (whiskerRightIso e r).hom = (whiskerRightIso e r).hom := by
  run_tac checkWrapperKind .gen
  rfl

example {a b c : B} {f g : a ⟶ b} (e : f ≅ g) (r : b ⟶ c) :
    (whiskerRightIso e r).inv = (whiskerRightIso e r).inv := by
  run_tac checkWrapperKind .gen
  rfl

-- Composition retains the generator even when the other factor is structural.
example {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    (e ≪≫ Iso.refl g).hom = (e ≪≫ Iso.refl g).hom := by
  run_tac checkWrapperKind .gen
  rfl

example {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((α_ f g h).symm ≪≫ α_ f g h).inv =
      ((α_ f g h).symm ≪≫ α_ f g h).inv := by
  run_tac checkWrapperKind .bicat
  rfl

example {C : Type uC} [Bicategory.{wC, vC} C] (F : B ⥤ᵖ C) (a : B) :
    (F.mapId a).symm.hom = (F.mapId a).symm.hom := by
  run_tac checkWrapperKind .functor
  rfl

example {C : Type uC} [Bicategory.{wC, vC} C] (F : B ⥤ᵖ C) (a : B) :
    (F.mapId a ≪≫ (F.mapId a).symm).inv =
      (F.mapId a ≪≫ (F.mapId a).symm).inv := by
  run_tac checkWrapperKind .functor
  rfl

example {C : Type uC} [Bicategory.{wC, vC} C] (F : B ⥤ᵖ C)
    (a : B) {x : C} (l : x ⟶ F.obj a) :
    (whiskerLeftIso l (F.mapId a)).hom = (whiskerLeftIso l (F.mapId a)).hom := by
  run_tac checkWrapperKind .functor
  rfl

example {C : Type uC} [Bicategory.{wC, vC} C] (F : B ⥤ᵖ C)
    (a : B) {x : C} (r : F.obj a ⟶ x) :
    (whiskerRightIso (F.mapId a) r).inv = (whiskerRightIso (F.mapId a) r).inv := by
  run_tac checkWrapperKind .functor
  rfl

-- The existing search can return none on a reflexive one-item word at fuel one.
-- No factorial search or timing value is needed to show that none is not a refutation.
example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η = η := by
  run_tac
    let some (_, lhs, _) := (← whnfR (← (← getMainGoal).getType)).eq? |
      throwError "functional client: expected bounded-search equation"
    let items ← CategoryTheory.Interchange.collect lhs #[] #[]
    unless items.size == 1 do
      throwError "functional client: bounded-search control lost its one item"
    let result ← CategoryTheory.Interchange.search items true 1 items 0 #[]
    unless result.isNone do
      throwError "functional client: expected the existing depth-bound result"
  rfl
end MathlibExtTest.CategoryTheory.Bicategory.Normalize.BlocksAuditReglueImportIntegrity
