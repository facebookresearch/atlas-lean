/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.TestAndSetMutex
public import Cslib.Foundations.Semantics.LTS.OmegaExecution

/-! # Progress of the test-and-set mutual exclusion protocol -/

@[expose] public section

namespace Cslib.Distributed.TestAndSetMutex

variable {n : ℕ}

/-- A run begins at the cleared lock and follows the canonical infinite execution relation
for the scheduled atomic actions. There is no crash step in this model.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§§18.1–18.3.1, Algorithm 18.1.

The CSLib encoding is derived here. -/
def IsRun (r : ℕ → State n) (a : ℕ → Action n) : Prop :=
  r 0 = initial ∧ lts.OmegaExecution ⟨r⟩ ⟨a⟩

/-- A process that remains outside its remainder region must be scheduled eventually,
from every such cutoff. In particular, failed test-and-set attempts still count as process
steps. Processes may stay in their remainder region forever. This is weaker than requiring
infinitely many moves of every process, and includes those fair no-crash executions.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.3.1, progress under fairness on pp. 152–153.

This sufficient process-fairness condition is derived here for the four-region model. -/
def Fair (r : ℕ → State n) (a : ℕ → Action n) : Prop :=
  ∀ i k, (∀ t ≥ k, (r t).pc i ≠ .remainder) → ∃ t ≥ k, (a t).1 = i

/-- The environment eventually finishes any critical section it starts. This is a premise
on the run, not a guarantee that the lock can finish a process's local work.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.2, the qualification after the deadlock-freedom condition, and Algorithm 18.1, line 3. -/
def CriticalTerminates (r : ℕ → State n) : Prop :=
  ∀ i k, (r k).pc i = .critical →
    ∃ t ≥ k, (r t).pc i = .critical ∧ (r (t + 1)).pc i = .exiting

/-- On every fair crash-free run with terminating critical sections, a trying process
implies a future entry by some process, and an exiting process implies a future return
from exit to remainder by some process. An already occupied critical region is not an entry.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.2, deadlock freedom (progress), and §18.3.1, pp. 152–153. -/
def DeadlockFree (n : ℕ) : Prop :=
  ∀ (r : ℕ → State n) (a : ℕ → Action n), IsRun r a → Fair r a → CriticalTerminates r →
    (∀ k, (∃ i, (r k).pc i = .trying) →
      ∃ t ≥ k, ∃ i, (r t).pc i = .trying ∧ (r (t + 1)).pc i = .critical) ∧
    (∀ k, (∃ i, (r k).pc i = .exiting) →
      ∃ t ≥ k, ∃ i, (r t).pc i = .exiting ∧ (r (t + 1)).pc i = .remainder)

/-- On every fair crash-free run with terminating critical sections, each particular process
that is trying or exiting must eventually leave that region.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.2, starvation freedom (lockout freedom). -/
def StarvationFree (n : ℕ) : Prop :=
  ∀ (r : ℕ → State n) (a : ℕ → Action n), IsRun r a → Fair r a → CriticalTerminates r →
    ∀ i k, ((r k).pc i = .trying ∨ (r k).pc i = .exiting) →
      ∃ t ≥ k, (r t).pc i ≠ (r k).pc i

variable {r : ℕ → State n} {a : ℕ → Action n}

private theorem next_state (h : IsRun r a) (k : ℕ) : r (k + 1) = step (a k) (r k) :=
  (show step (a k) (r k) = r (k + 1) from h.2 k).symm

private theorem run_reachable (h : IsRun r a) (k : ℕ) : lts.CanReach initial (r k) := by
  induction k with
  | zero => rw [h.1]; exact ⟨[], .refl⟩
  | succ k ih =>
    obtain ⟨σ, hσ⟩ := ih
    exact ⟨σ ++ [a k], LTS.MTr.stepR _ hσ (next_state h k).symm⟩

-- While there has been no move of this process, its non-remainder region persists. Thus
-- fairness supplies its first move with the same region still in place.
private theorem move_in_region (h : IsRun r a) (hf : Fair r a) {i : Fin n} {k : ℕ} {p : Region}
    (hp : p ≠ .remainder) (hpc : (r k).pc i = p) :
    ∃ t ≥ k, (a t).1 = i ∧ (r t).pc i = p := by
  by_contra he
  have hsame : ∀ t ≥ k, (r t).pc i = p := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hpc
    | succ t ht ih =>
      have hne : i ≠ (a t).1 := fun hm => he ⟨t, ht, hm.symm, ih⟩
      rw [next_state h t, step_other _ hne, ih]
  obtain ⟨t, ht, hm⟩ := hf i k (fun t ht => (hsame t ht).trans_ne hp)
  exact he ⟨t, ht, hm, hsame t ht⟩

private theorem exits_at (h : IsRun r a) (hf : Fair r a) {i : Fin n} {k : ℕ}
    (hk : (r k).pc i = .exiting) :
    ∃ t ≥ k, (r t).pc i = .exiting ∧ (r (t + 1)).pc i = .remainder ∧
      (r (t + 1)).lock = false := by
  obtain ⟨t, ht, hm, hs⟩ := move_in_region h hf (by decide) hk
  have hh := step_exit (r t) (a t) (hm.symm ▸ hs)
  refine ⟨t, ht, hs, ?_⟩
  rw [next_state h t, ← hm]
  exact hh

/-- **Deadlock freedom.** An exiting process gets to reset. For entry, a held lock has an
owner in its critical or exit region, so the owner eventually clears it. A clear bit either
allows an intervening entry immediately or stays clear until a waiting process moves.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.3.1, Algorithm 18.1 and the progress proof on pp. 152–153. -/
theorem deadlock_free (n : ℕ) : DeadlockFree n := by
  intro r a h hf hc
  constructor
  · rintro k ⟨i, hi⟩
    by_contra hno
    have hno' (t : ℕ) (ht : k ≤ t) (j : Fin n) (hp : (r t).pc j = .trying) :
        (r (t + 1)).pc j ≠ .critical := fun hq => hno ⟨t, ht, j, hp, hq⟩
    have htrying : ∀ t ≥ k, (r t).pc i = .trying := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hi
      | succ t ht ih =>
        rw [next_state h t]
        by_cases hm : i = (a t).1
        · have hp : (r t).pc (a t).1 = .trying := hm ▸ ih
          cases hb : (r t).lock
          · have hstep := (step_acquire _ _ hp hb).1
            rw [← next_state h t] at hstep
            exact (hno' t ht _ hp hstep).elim
          · rw [step_busy _ _ hp hb]
            exact ih
        · rw [step_other _ hm, ih]
    have hfree : ∃ u ≥ k, (r u).lock = false := by
      cases hb : (r k).lock
      · exact ⟨k, le_rfl, hb⟩
      · obtain ⟨j, hj⟩ := (lock_has_unique_holder (run_reachable h k)).1.mp hb
        have hExit : ∃ v ≥ k, (r v).pc j = .exiting := by
          rcases hj with hc' | he'
          · obtain ⟨t, ht, _, he⟩ := hc j k hc'
            exact ⟨t + 1, by omega, he⟩
          · exact ⟨k, le_rfl, he'⟩
        obtain ⟨v, hv, hvE⟩ := hExit
        obtain ⟨t, ht, _, _, hb'⟩ := exits_at h hf hvE
        exact ⟨t + 1, by omega, hb'⟩
    obtain ⟨u, hu, hbu⟩ := hfree
    have hclear : ∀ t ≥ u, (r t).lock = false := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hbu
      | succ t ht ih =>
        have hn : (r t).pc (a t).1 ≠ .trying := by
          intro hp
          have ht' := (step_acquire _ _ hp ih).1
          rw [← next_state h t] at ht'
          exact hno' t (hu.trans ht) _ hp ht'
        rw [next_state h t]
        exact step_clear _ _ ih hn
    obtain ⟨t, ht, hm⟩ := hf i u (fun t ht => by simp [htrying t (hu.trans ht)])
    have hp : (r t).pc (a t).1 = .trying := hm.symm ▸ htrying t (hu.trans ht)
    have hstep := (step_acquire _ _ hp (hclear t ht)).1
    rw [← next_state h t] at hstep
    exact hno' t (hu.trans ht) _ hp hstep
  · rintro k ⟨i, hi⟩
    obtain ⟨t, ht, hs, he, _⟩ := exits_at h hf hi
    exact ⟨t, ht, i, hs, he⟩

end Cslib.Distributed.TestAndSetMutex
