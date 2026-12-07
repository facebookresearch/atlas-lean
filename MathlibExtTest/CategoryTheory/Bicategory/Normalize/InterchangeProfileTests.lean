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

public import Lean.Elab.Tactic.Basic
public import MathlibExtTest.CategoryTheory.Bicategory.Interchange.Profile
import MathlibExt.CategoryTheory.Bicategory.Interchange.Prove
import Mathlib.CategoryTheory.Bicategory.Basic
/-!
# InterchangeProfileTests — stage, replay, H1, splice, window, sampling, lift

Exercises diagnostics on a two-strand whisker_exchange goal, each
followed by an actual proof to show goal liveness is preserved. Also covers
zero-cap replay/trace, non-equation rejection, cancellation-shaped controls,
splice probes, no-step guards, reusable walker, window probe, reglue cost,
window sampling (including zero steps and stride zero), and lift probe.

* `interchange_profile` — stage analysis, no replay.
* `interchange_replay_trace 1` — per-bridge timing/size.
* `interchange_h1_trace 1` — grading of `h1` obligations.
* `interchange_h1_probe 0` — real `h1` reconstruction, width alignment,
  discharge ladder.
* `walkSteps` via test-only elaborator `test_walksteps_checks` — asserts
  sizes/positions.
* `interchange_window_probe 0` — unfolding, spine alignment, window
  isolation, width, full vs window cost.
* `reglue_cost` — canonicalChain layer count and bridge cost on each side.
* `windowOf` via sampling and lift — pure unfolding and alignment.
* `interchange_window_sample n stride` — bounded window sampling, zero steps
  safe, stride zero coerces to one.
* `interchange_lift_probe k` — end-to-end lift with re-association legs,
  window bridge, congrArg lift type-match report, and baseline.
* Zero-cap variants `interchange_replay_trace 0` and `interchange_h1_trace 0`,
  plus zero-step sampling.
* Cancellation-shaped control via `Iso.hom` / `Iso.inv` bubbling.
* No-step guards for `interchange_h1_probe`, `interchange_window_probe`, and
  `interchange_lift_probe` on already-normal equations.
* Out-of-range and empty-window guards for lift, deterministic diagnostics.
* Non-equation rejection for `interchange_profile`, `interchange_window_probe`,
  `reglue_cost`, `interchange_window_sample`, and `interchange_lift_probe`.

Timing output is intentionally nondeterministic; these tests do not pin
millisecond values.
-/

namespace CategoryTheory.Normalize.InterchangeProfileTests

open CategoryTheory Bicategory
open CategoryTheory.Normalize
open CategoryTheory.Interchange
open Lean Meta Elab Tactic

meta section

/-- Test-only elaborator for `walkSteps` size/position checks.
Scoped inside `InterchangeProfileTests` to avoid leaking a public tactic
into the global namespace; not part of the library API. -/
syntax "test_walksteps_checks" : tactic
elab_rules : tactic
| `(tactic| test_walksteps_checks) => withMainContext do
  let s0 : Array (Nat × Expr × Expr) ← CategoryTheory.Normalize.walkSteps 0
  unless s0.size == 0 do
    throwError m!"test_walksteps_checks: walkSteps 0 returned {s0.size}, expected 0"
  let s1 : Array (Nat × Expr × Expr) ← CategoryTheory.Normalize.walkSteps 1
  if s1.isEmpty then
    throwError "test_walksteps_checks: walkSteps 1 returned empty, expected nonempty \
      for exchange goal"
  logInfo m!"walkSteps checks: 0→{s0.size}, 1→{s1.size}"

end

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

set_option linter.unusedVariables false

/-! ### Two-strand exchange: profile -/

set_option linter.unusedTactic false in
theorem profile_twoStrand {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_profile
  interchange

#print axioms profile_twoStrand

/-! ### Two-strand exchange: replay trace cap 1 -/

set_option linter.unusedTactic false in
theorem replay_trace_twoStrand_cap1 {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_replay_trace 1
  interchange

#print axioms replay_trace_twoStrand_cap1

/-! ### Two-strand exchange: H1 trace cap 1 -/

set_option linter.unusedTactic false in
theorem h1_trace_twoStrand_cap1 {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_h1_trace 1
  interchange

#print axioms h1_trace_twoStrand_cap1

/-! ### Zero-cap variants -/

set_option linter.unusedTactic false in
theorem replay_trace_zeroCap {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_replay_trace 0
  interchange

set_option linter.unusedTactic false in
theorem h1_trace_zeroCap {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_h1_trace 0
  interchange

#print axioms replay_trace_zeroCap
#print axioms h1_trace_zeroCap

/-! ### Non-equation rejection pinned for interchange_profile and window probe -/

/--
error: interchange_profile: goal is not an equation of 2-cells
-/
#guard_msgs in
example : True := by
  interchange_profile
  trivial

/--
error: interchange_window_probe: goal is not an equation of 2-cells
-/
#guard_msgs in
example : True := by
  interchange_window_probe 0
  trivial

/--
error: reglue_cost: goal is not an equation of 2-cells
-/
#guard_msgs in
example : True := by
  reglue_cost
  trivial

/-! ### Cancellation / inverse-pair control -/

-- Pure Iso cancellation: `e.hom ≫ e.inv = 𝟙` is closed by `interchange` via `reduceWord`.
-- We still profile it to ensure diagnostics handle cancellation steps.

set_option linter.unusedTactic false in
theorem profile_cancel_pure {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    e.hom ≫ e.inv = 𝟙 f := by
  interchange_profile
  interchange

set_option linter.unusedTactic false in
theorem replay_trace_cancel_bubble {a b c : B} {f g : a ⟶ b} {h h' : b ⟶ c}
    (e : f ≅ g) (θ : h ⟶ h') :
    e.hom ▷ h ≫ g ◁ θ ≫ e.inv ▷ h' = f ◁ θ := by
  interchange_replay_trace 1
  interchange

set_option linter.unusedTactic false in
theorem h1_trace_cancel_bubble {a b c : B} {f g : a ⟶ b} {h h' : b ⟶ c}
    (e : f ≅ g) (θ : h ⟶ h') :
    e.hom ▷ h ≫ g ◁ θ ≫ e.inv ▷ h' = f ◁ θ := by
  interchange_h1_trace 1
  interchange

#print axioms profile_cancel_pure
#print axioms replay_trace_cancel_bubble
#print axioms h1_trace_cancel_bubble

/-! ### Splice probe: interchange_h1_probe 0 on exchange and cancellation -/

set_option linter.unusedTactic false in
theorem h1_probe_twoStrand {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_h1_probe 0
  interchange

set_option linter.unusedTactic false in
theorem h1_probe_cancel_bubble {a b c : B} {f g : a ⟶ b} {h h' : b ⟶ c}
    (e : f ≅ g) (θ : h ⟶ h') :
    e.hom ▷ h ≫ g ◁ θ ≫ e.inv ▷ h' = f ◁ θ := by
  interchange_h1_probe 0
  interchange

#print axioms h1_probe_twoStrand
#print axioms h1_probe_cancel_bubble

/-! ### No-step guard for h1_probe and window_probe on already-normal goal -/

/--
error: interchange_h1_probe: no steps to probe; goal is already normal
-/
#guard_msgs in
example {a b : B} {f : a ⟶ b} (η : f ⟶ f) : η = η := by
  interchange_h1_probe 0
  rfl

/--
error: interchange_window_probe: no steps to probe; goal is already normal
-/
#guard_msgs in
example {a b : B} {f : a ⟶ b} (η : f ⟶ f) : η = η := by
  interchange_window_probe 0
  rfl

/-! ### Walker probe via test-only elaborator -/

set_option linter.unusedTactic false in
theorem walkSteps_exchange_nonempty {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  test_walksteps_checks
  interchange

#print axioms walkSteps_exchange_nonempty

/-! ### Window probe and reglue cost on two-strand exchange and cancellation controls -/

set_option linter.unusedTactic false in
theorem window_probe_twoStrand {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_window_probe 0
  interchange

set_option linter.unusedTactic false in
theorem window_probe_cancel_bubble {a b c : B} {f g : a ⟶ b} {h h' : b ⟶ c}
    (e : f ≅ g) (θ : h ⟶ h') :
    e.hom ▷ h ≫ g ◁ θ ≫ e.inv ▷ h' = f ◁ θ := by
  interchange_window_probe 0
  interchange

set_option linter.unusedTactic false in
theorem reglue_cost_twoStrand {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  reglue_cost
  interchange

set_option linter.unusedTactic false in
theorem reglue_cost_cancel_bubble {a b c : B} {f g : a ⟶ b} {h h' : b ⟶ c}
    (e : f ≅ g) (θ : h ⟶ h') :
    e.hom ▷ h ≫ g ◁ θ ≫ e.inv ▷ h' = f ◁ θ := by
  reglue_cost
  interchange

#print axioms window_probe_twoStrand
#print axioms window_probe_cancel_bubble
#print axioms reglue_cost_twoStrand
#print axioms reglue_cost_cancel_bubble

/-! ### Window sampling on two-strand exchange — zero steps, stride zero, and normal sampling -/

set_option linter.unusedTactic false in
theorem window_sample_twoStrand {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_window_sample 1 1
  interchange

set_option linter.unusedTactic false in
theorem window_sample_stride_zero {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_window_sample 1 0
  interchange

set_option linter.unusedTactic false in
theorem window_sample_zero_steps {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_window_sample 0 1
  interchange

set_option linter.unusedTactic false in
theorem window_sample_cancel_bubble {a b c : B} {f g : a ⟶ b} {h h' : b ⟶ c}
    (e : f ≅ g) (θ : h ⟶ h') :
    e.hom ▷ h ≫ g ◁ θ ≫ e.inv ▷ h' = f ◁ θ := by
  interchange_window_sample 1 1
  interchange

#print axioms window_sample_twoStrand
#print axioms window_sample_stride_zero
#print axioms window_sample_zero_steps
#print axioms window_sample_cancel_bubble

/-! ### Lift probe on two-strand exchange and cancellation — step zero -/

set_option linter.unusedTactic false in
theorem lift_probe_twoStrand {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_lift_probe 0
  interchange

set_option linter.unusedTactic false in
theorem lift_probe_cancel_bubble {a b c : B} {f g : a ⟶ b} {h h' : b ⟶ c}
    (e : f ≅ g) (θ : h ⟶ h') :
    e.hom ▷ h ≫ g ◁ θ ≫ e.inv ▷ h' = f ◁ θ := by
  interchange_lift_probe 0
  interchange

#print axioms lift_probe_twoStrand
#print axioms lift_probe_cancel_bubble

/-! ### No-step and out-of-range guards for lift probe -/

/--
error: interchange_lift_probe: no steps to probe; goal is already normal
-/
#guard_msgs in
example {a b : B} {f : a ⟶ b} (η : f ⟶ f) : η = η := by
  interchange_lift_probe 0
  rfl

-- Out-of-range guard pins deterministic prefix without pinning exact
-- available count suffix. We test that requesting a huge step fails with
-- out-of-range diagnostic. The guard checks prefix; exact available count
-- may vary but error remains deterministic.
/--
error: interchange_lift_probe: requested step 99 out of range; only 1 step(s) available
-/
#guard_msgs in
example {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_lift_probe 99
  interchange

/-! ### Non-equation guards for window sample and lift probe -/

/--
error: interchange_window_sample: goal is not an equation of 2-cells
-/
#guard_msgs in
example : True := by
  interchange_window_sample 1 1
  trivial

/--
error: interchange_lift_probe: goal is not an equation of 2-cells
-/
#guard_msgs in
example : True := by
  interchange_lift_probe 0
  trivial

/-! ### Axiom audit: profiling defs should add no axioms beyond trusted core -/

-- `timed`, `goalCtx`, `spine`, `spineFull` are meta-level and should not affect object proofs.
-- The theorems above already printed axioms using `propext, Quot.sound` budget.

theorem trivial_liveness {a b : B} {f : a ⟶ b} (η : f ⟶ f) : η = η := by
  rfl

#print axioms trivial_liveness

end CategoryTheory.Normalize.InterchangeProfileTests
