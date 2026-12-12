/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Machines.Turing.MultiTape.Space
public import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Deterministic stretches of a step relation

Bookkeeping for analysing all runs of a nondeterministic machine, on top of CSLib's
`Relation.RelatesInSteps` (runs of exactly `n` steps). `DetPath S W H n a b` is a deterministic
stretch of `n` steps from `a` to `b`: every configuration before `b` is not halted (`H`), lies in
the window `W` and has exactly one successor. A run starting at `a` either ends inside such a
stretch, or passes through `b` (`DetPath.split`).

## Main definitions

- `Cslib.Complexity.RegProgNL.DetPath`: deterministic stretches.

## Main results

- `Cslib.Complexity.RegProgNL.DetPath.split`: a run from the start of a deterministic stretch ends
  inside it or passes through its end.
- `Cslib.Complexity.RegProgNL.relatesInSteps_get`,
  `Cslib.Complexity.RegProgNL.exists_runPath_of_relatesInSteps`: run paths of a multi-tape
  machine as runs and back.
-/

@[expose] public section

namespace Cslib.Complexity.RegProgNL

open Relation

variable {α : Type*} (S : α → α → Prop)

/-- **Deterministic stretches.** `DetPath S W H n a b` holds when `S` leads from `a` to `b` in `n`
steps through configurations that are not halted (`¬ H`), lie in `W` and have exactly one
successor, `b` itself excepted. -/
inductive DetPath (W H : α → Prop) : ℕ → α → α → Prop
  | zero (a : α) : DetPath W H 0 a a
  | succ {n : ℕ} {a b c : α} : ¬ H a → W a → (∀ c', S a c' ↔ c' = b) → DetPath W H n b c →
      DetPath W H (n + 1) a c

variable {S} {W H : α → Prop}

namespace DetPath

/-- **Deterministic stretches compose.** Stretches of `m` and `n` steps through a common
configuration form a stretch of `m + n` steps. -/
theorem trans {m n : ℕ} {a b c : α} (h₁ : DetPath S W H m a b) (h₂ : DetPath S W H n b c) :
    DetPath S W H (m + n) a c := by
  induction h₁ with
  | zero => simpa using h₂
  | succ hh hw hs _ ih => rw [Nat.add_right_comm]; exact .succ hh hw hs (ih h₂)

/-- **A deterministic stretch is a run.** A stretch of `n` steps from `a` to `b` is a run of `n`
steps of `S` from `a` to `b`. -/
theorem relatesInSteps {n : ℕ} {a b : α} (h : DetPath S W H n a b) : RelatesInSteps S a b n := by
  induction h with
  | zero => exact .refl _
  | succ _ _ hs _ ih => exact .head _ _ _ _ ((hs _).2 rfl) ih

/-- **One deterministic step.** A configuration that is not halted, lies in `W` and has the unique
successor `b` starts a deterministic stretch of one step to `b`. -/
theorem single {a b : α} (hh : ¬ H a) (hw : W a) (hs : ∀ c', S a c' ↔ c' = b) :
    DetPath S W H 1 a b := .succ hh hw hs (.zero b)

/-- **Stretches of no steps.** A deterministic stretch of `0` steps ends where it starts. -/
theorem eq_of_zero {a b : α} (h : DetPath S W H 0 a b) : a = b := by
  cases h; rfl

/-- **Runs through a deterministic stretch.** If `DetPath S W H m a b` and `S` relates `a` to `e`
in `N` steps, then either the run ends inside the stretch, at a configuration `e` in `W` that is
not halted, with `N < m`; or $m \le N$ and the run passes through `b`, continuing with a run of
`N - m` steps from `b` to `e`. -/
theorem split {m N : ℕ} {a b e : α} (h : DetPath S W H m a b) (hr : RelatesInSteps S a e N) :
    (N < m ∧ W e ∧ ¬ H e) ∨ (m ≤ N ∧ RelatesInSteps S b e (N - m)) := by
  induction h generalizing N with
  | zero => exact .inr ⟨Nat.zero_le _, by simpa using hr⟩
  | @succ n a b c hh hw hs _ ih =>
    cases N with
    | zero =>
      obtain rfl := hr.zero
      exact .inl ⟨Nat.succ_pos _, hw, hh⟩
    | succ N =>
      obtain ⟨b', hb', hr'⟩ := hr.succ'
      rw [(hs _).1 hb'] at hr'
      rcases ih hr' with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨by omega, h₂, h₃⟩
      · exact .inr ⟨by omega, by simpa [Nat.add_sub_add_right] using h₂⟩

/-- **Halting runs through a deterministic stretch.** A run from `a` to a halted configuration
passes through the end `b` of a deterministic stretch from `a`. -/
theorem split_halt {m N : ℕ} {a b e : α} (h : DetPath S W H m a b)
    (hr : RelatesInSteps S a e N) (he : H e) : m ≤ N ∧ RelatesInSteps S b e (N - m) := by
  rcases h.split hr with ⟨-, -, h'⟩ | h'
  · exact absurd he h'
  · exact h'

end DetPath

/-! ### Run paths of multi-tape machines -/

open _root_.Turing

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- **Configurations on a run path are reached by runs.** The configuration at index `i` of a run
path is reached from its head by a run of `i` steps. -/
theorem relatesInSteps_get {ntm : MultiTapeNTM k Symbol State} (p : ntm.RunPath input) :
    ∀ (i : ℕ) (hi : i < p.length + 1), RelatesInSteps ntm.Step p.head (p ⟨i, hi⟩) i
  | 0, _ => .refl _
  | i + 1, hi => .tail _ _ _ _ (relatesInSteps_get p i (by omega)) (p.step ⟨i, by omega⟩)

/-- **Runs give run paths.** A run of `n` steps from `a` to `b` is a run path from `a` to `b`. -/
theorem exists_runPath_of_relatesInSteps {ntm : MultiTapeNTM k Symbol State} {n : ℕ}
    {a b : Cfg k Symbol State input} (h : RelatesInSteps ntm.Step a b n) :
    ∃ p : ntm.RunPath input, p.head = a ∧ p.last = b := by
  induction h with
  | refl => exact ⟨.singleton _ a, rfl, rfl⟩
  | tail b c n _ hs ih =>
    obtain ⟨p, hp, hl⟩ := ih
    exact ⟨p.snoc c (by rw [hl]; exact hs), by simpa using hp, by simp⟩

end Cslib.Complexity.RegProgNL
