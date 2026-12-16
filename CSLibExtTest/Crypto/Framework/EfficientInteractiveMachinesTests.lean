/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.EfficientInteractiveMachines
import Mathlib.Tactic.Linarith

/-!
# Tests for efficient interactive machines

* A machine with no work tapes and a single state that halts at its first step, replying with the
  empty message: in every environment it halts almost surely, it never takes more than one step,
  and it is efficient, with the deadline `1` and the error `0`.
* For any machine that halts almost surely, a polynomial deadline that is exceeded with
  probability `0` in every environment makes the machine efficient.
* An efficient machine exceeds its deadline with probability at most its error, in every
  environment.
-/

@[expose] public section

namespace Cslib.Crypto.FrameworkTests.EfficientInteractiveMachines

open Cslib.Crypto.Framework Cslib.Crypto.Framework.Interactive

/-- A machine with no work tapes and one state that halts at its first step, replying with the
empty message. -/
def haltAtOnce : Machine 0 0 0 where
  initialState := 0
  transition _ _ _ _ _ := (⟨0, fun i => i.elim0, none, none⟩, some fun i => i.elim0)
  haltReplies _ _ _ _ _ _ := rfl

/-- Every execution of `haltAtOnce` reachable in `n` scheduling transitions is still running with
no machine step taken, or halted after exactly one step. -/
theorem haltAtOnce_support (κ : ℕ+) (E : Environment 0) (n : ℕ) :
    ∀ x ∈ (haltAtOnce.run κ E n).support,
      (x.configuration.state = some 0 ∧ x.steps = 0) ∨
        (x.configuration.state = none ∧ x.steps = 1) := by
  induction n with
  | zero =>
    intro x hx
    simp only [Machine.run, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    left
    simp [Machine.initial, haltAtOnce]
  | succ n ih =>
    intro x hx
    simp only [Machine.run, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rcases ih y hy with ⟨hs, h0⟩ | ⟨hs, h1⟩
    · unfold Machine.advance at hxy
      rw [hs] at hxy
      simp only at hxy
      split_ifs at hxy with ha
      · simp only [PMF.support_map, Set.mem_image] at hxy
        obtain ⟨m, -, rfl⟩ := hxy
        left
        exact ⟨hs, h0⟩
      · simp only [PMF.support_map, Set.mem_image] at hxy
        obtain ⟨r, -, rfl⟩ := hxy
        right
        simp [haltAtOnce, Turing.Action.apply, h0]
    · unfold Machine.advance at hxy
      rw [hs] at hxy
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hxy
      subst hxy
      right
      exact ⟨hs, h1⟩

/-- After two scheduling transitions, the delivery of the first message and the machine's first
step, every execution of `haltAtOnce` has halted. -/
theorem haltAtOnce_run_two (κ : ℕ+) (E : Environment 0) :
    ∀ x ∈ (haltAtOnce.run κ E 2).support, x.configuration.Halted := by
  intro x hx
  simp only [Machine.run, PMF.pure_bind, PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  unfold Machine.advance at hy
  simp only [Machine.initial, haltAtOnce, Turing.Cfg.init, ↓reduceIte, PMF.support_map,
    Set.mem_image] at hy
  obtain ⟨m, -, rfl⟩ := hy
  unfold Machine.advance at hxy
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.support_map, Set.mem_image] at hxy
  obtain ⟨r, -, rfl⟩ := hxy
  simp [Turing.Cfg.Halted, Turing.Action.apply, haltAtOnce]

/-- `haltAtOnce` halts almost surely, for every security parameter and every environment. -/
theorem haltAtOnce_almostSurelyHalts : haltAtOnce.AlmostSurelyHalts := by
  intro κ E
  apply le_antisymm
  · refine iSup_le fun n => ?_
    calc (haltAtOnce.run κ E n).toOuterMeasure {x | x.configuration.Halted}
        ≤ (haltAtOnce.run κ E n).toOuterMeasure Set.univ :=
          MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
  · refine le_iSup_of_le 2 (le_of_eq ?_)
    exact ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2
      fun x hx => haltAtOnce_run_two κ E x hx).symm

/-- `haltAtOnce` never takes more than one step, so it exceeds the deadline `1` with probability
`0`. -/
theorem haltAtOnce_overrun (κ : ℕ+) (E : Environment 0) :
    haltAtOnce.overrunProbability κ E 1 = 0 := by
  unfold Machine.overrunProbability
  have h : ∀ n, (haltAtOnce.run κ E n).toOuterMeasure {x | 1 < x.steps} = 0 := by
    intro n
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro x hx hlt
    rcases haltAtOnce_support κ E n x hx with ⟨-, h0⟩ | ⟨-, h1⟩
    · simp [h0] at hlt
    · simp [h1] at hlt
  simp [h]

/-- Zero overrun probability past a polynomial deadline, in every environment, makes a machine that
halts almost surely efficient, with the error `0`. -/
theorem efficient_of_overrun_eq_zero {tapes states width : ℕ}
    (M : {M : Machine tapes states width // M.AlmostSurelyHalts}) (p : Polynomial ℕ)
    (h : ∀ (κ : ℕ+) (E : Environment width), M.val.overrunProbability κ E (p.eval κ.val) = 0) :
    (efficientInteractiveMachine tapes states width).val M :=
  ((efficientInteractiveMachine tapes states width).property M).2
    ⟨p, fun _ => 0, fun _ => le_rfl, negligibleAdv_zero, fun κ E => (h κ E).le⟩

/-- `haltAtOnce` is efficient, with the constant deadline `1` and the error `0`. -/
example : (efficientInteractiveMachine 0 0 0).val ⟨haltAtOnce, haltAtOnce_almostSurelyHalts⟩ :=
  efficient_of_overrun_eq_zero _ 1 fun κ E => by simpa using haltAtOnce_overrun κ E

/-- An efficient machine exceeds its deadline with probability at most its error, in every
environment. -/
example {tapes states width : ℕ} (M : {M : Machine tapes states width // M.AlmostSurelyHalts})
    (h : (efficientInteractiveMachine tapes states width).val M) :
    ∃ p : Polynomial ℕ, ∃ ε : ℕ → ℝ, NegligibleAdv ε ∧
      ∀ (κ : ℕ+) (E : Environment width),
        M.val.overrunProbability κ E (p.eval κ.val) ≤ ε κ.val := by
  obtain ⟨p, ε, -, hε, hb⟩ := ((efficientInteractiveMachine tapes states width).property M).1 h
  exact ⟨p, ε, hε, hb⟩

end Cslib.Crypto.FrameworkTests.EfficientInteractiveMachines
