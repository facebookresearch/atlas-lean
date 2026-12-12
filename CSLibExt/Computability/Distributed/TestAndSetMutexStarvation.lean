/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.TestAndSetMutexProgress

/-! # A fair test-and-set execution that starves one process -/

@[expose] public section

namespace Cslib.Distributed.TestAndSetMutex

private theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by
  have : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  exact this i

private def loopRegion (phase : ℕ) : Region :=
  if phase = 1 then .trying
  else if phase = 2 ∨ phase = 3 then .critical
  else if phase = 4 then .exiting
  else .remainder

-- Every slot finds process 1 trying. Process 0 wins, lets 1's attempt fail, then releases.
private def loopState (phase : ℕ) : State 2 :=
  ⟨fun i => if i = 0 then loopRegion phase else .trying,
    decide (phase = 2 ∨ phase = 3 ∨ phase = 4)⟩

private def loopAction (phase : ℕ) : Action 2 := (if phase = 2 then 1 else 0, true)

private def witnessState : ℕ → State 2
  | 0 => initial
  | k + 1 => loopState (k % 5)

private def witnessAction : ℕ → Action 2
  | 0 => (1, true)
  | k + 1 => loopAction (k % 5)

private theorem state_eq {s t : State 2} (hp : s.pc = t.pc) (hl : s.lock = t.lock) :
    s = t := by cases s; cases t; simp_all

private theorem loop_step (phase : ℕ) (hp : phase < 5) :
    step (loopAction phase) (loopState phase) = loopState ((phase + 1) % 5) := by
  have h : phase = 0 ∨ phase = 1 ∨ phase = 2 ∨ phase = 3 ∨ phase = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> apply state_eq <;> decide

private theorem witness_isRun : IsRun witnessState witnessAction := by
  refine ⟨rfl, fun k => ?_⟩
  change step (witnessAction k) (witnessState k) = witnessState (k + 1)
  cases k with
  | zero =>
    apply state_eq
    · funext i
      rcases fin_two i with rfl | rfl <;> decide
    · decide
  | succ k =>
    change step (loopAction (k % 5)) (loopState (k % 5)) = loopState ((k + 1) % 5)
    rw [Nat.add_mod k 1 5]
    exact loop_step (k % 5) (Nat.mod_lt _ (by decide))

private theorem witness_scheduled (i : Fin 2) (k : ℕ) :
    ∃ t ≥ k, (witnessAction t).1 = i := by
  rcases fin_two i with rfl | rfl
  · refine ⟨5 * k + 1, by omega, ?_⟩
    change (loopAction ((5 * k) % 5)).1 = 0
    rw [show (5 * k) % 5 = 0 by omega]
    rfl
  · refine ⟨5 * k + 3, by omega, ?_⟩
    change (loopAction ((5 * k + 2) % 5)).1 = 1
    rw [show (5 * k + 2) % 5 = 2 by omega]
    rfl

private theorem witness_trying (k : ℕ) (hk : 1 ≤ k) : (witnessState k).pc 1 = .trying := by
  cases k with
  | zero => omega
  | succ k => rfl

private theorem witness_terminates : CriticalTerminates witnessState := by
  intro i k hk
  rcases fin_two i with rfl | rfl
  · refine ⟨5 * k + 4, by omega, ?_, ?_⟩
    · change (loopState ((5 * k + 3) % 5)).pc 0 = .critical
      rw [show (5 * k + 3) % 5 = 3 by omega]
      rfl
    · change (loopState ((5 * k + 4) % 5)).pc 0 = .exiting
      rw [show (5 * k + 4) % 5 = 4 by omega]
      rfl
  · cases k with
    | zero => exact Region.noConfusion hk
    | succ k => exact Region.noConfusion hk

/-- **Fair starvation execution.** With two processes, both are scheduled arbitrarily late
and each critical section terminates, but process `1` stays trying from its first request.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.3.1, the starvation example on p. 153.

The explicit periodic execution is derived here. -/
theorem starvation_execution : ∃ (r : ℕ → State 2) (a : ℕ → Action 2),
    IsRun r a ∧ (∀ i k, ∃ t ≥ k, (a t).1 = i) ∧ CriticalTerminates r ∧
      ∀ k ≥ 1, (r k).pc 1 = .trying :=
  ⟨witnessState, witnessAction, witness_isRun, witness_scheduled,
    witness_terminates, witness_trying⟩

/-- **Test-and-set is not starvation-free**, even with two processes that are both scheduled
infinitely often and have terminating critical sections.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.3.1, the starvation example on p. 153. -/
theorem not_starvation_free : ¬ StarvationFree 2 := by
  intro h
  obtain ⟨r, a, hrun, hfair, hterm, hstay⟩ := starvation_execution
  have hf : Fair r a := fun i k _ => hfair i k
  obtain ⟨t, ht, hne⟩ := h r a hrun hf hterm 1 1 (Or.inl (hstay _ le_rfl))
  exact hne ((hstay t ht).trans (hstay _ le_rfl).symm)

/-- **Mutual exclusion from a test-and-set bit.** The protocol guarantees mutual exclusion
and deadlock freedom for any number of processes, but does not guarantee starvation freedom
(already with two processes).

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.3.1, Algorithm 18.1 and its safety and progress arguments, pp. 152–153. -/
theorem solves_but_can_starve :
    (∀ n, (∀ (s : State n), lts.CanReach initial s → ∀ i j,
      s.pc i = .critical → s.pc j = .critical → i = j) ∧ DeadlockFree n) ∧
      ¬ StarvationFree 2 :=
  ⟨fun n => ⟨fun _ hs _ _ hi hj => mutual_exclusion hs hi hj, deadlock_free n⟩,
    not_starvation_free⟩

end Cslib.Distributed.TestAndSetMutex
