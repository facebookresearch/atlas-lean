/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lamport's bakery algorithm: starvation freedom
-/
module

public import CSLibExt.Algorithms.Concurrency.Bakery
public import CSLibExt.Foundations.Semantics.LTS.CslibBridge
public import Mathlib.Data.Nat.Find

/-!
# Lamport's bakery algorithm: starvation freedom

Starvation freedom for the two-process bakery algorithm of `Bakery.lean`
(Lamport, CACM 17(8), 1974), over atomic, sequentially consistent registers.
On runs from `initial`, `bakery_starvation_free_of_weakFair` proves that a process
requesting entry reaches its critical section under weak fairness outside `ncs`.
These moves are always enabled, including blocked waiting moves that stutter.
Leaving `ncs` is not subject to fairness: another process may remain there
forever. A run still consists of one scheduled process move at every time.

`IsRun` is equivalent to an upstream `OmegaExecution` starting at `initial`,
via `isRun_iff_omegaExecution`. The liveness statements use these schedules
directly, rather than LTL formulas.

The stronger condition `Fair` schedules every process infinitely often,
including moves leaving `ncs`. Under it, `bakery_starvation_free` and
`bakery_critical_infinitely_often` hold. Repeated entry fails in general
under `WeakFair`: if only `p0`
moves, `p1` remains in `ncs` and never reaches its critical section.

When both processes keep moving, the proof follows the first-come-first-served
argument. Once process `i` holds
its ticket `N` and waits, the other process `j` can take at most a bounded
number of moves before it is stuck at `waitNumber` behind `i` (`waitMeasure`
decreases at each of its moves): if `j` reads a ticket after `i` has taken
`N`, its own ticket exceeds `N`. While `j` is stuck, `choosing[j]` is down and
`i` comes first, so the next two moves of `i` take it into its critical
section. If the other process stops moving, weak fairness forces it to stop
in `ncs`; its ticket and choosing flag are then zero and false, so the
requester can enter.
-/

@[expose] public section

namespace Cslib.Algorithms.Concurrency.Bakery

/-! ## Moves of the other process -/

section Other

variable {i j : Proc} (hij : j ≠ i) (s : State)
include hij

theorem step_pc_of_ne : (step j s).pc i = s.pc i := by
  unfold step; split <;> (try split) <;> simp [Function.update_of_ne (Ne.symm hij)]

theorem step_number_of_ne : (step j s).number i = s.number i := by
  unfold step; split <;> (try split) <;> simp [Function.update_of_ne (Ne.symm hij)]

theorem step_tmp_of_ne : (step j s).tmp i = s.tmp i := by
  unfold step; split <;> (try split) <;> simp [Function.update_of_ne (Ne.symm hij)]

end Other

theorem Before.not_symm {s : State} {i j : Proc} (hij : i ≠ j) (h : Before s i j) :
    ¬ Before s j i := by
  cases i <;> cases j <;> simp_all [Before] <;> omega

theorem Before.of_not {s : State} {i j : Proc} (hij : i ≠ j) (h : ¬ Before s i j) :
    Before s j i := by
  cases i <;> cases j <;> simp_all [Before] <;> omega

/-! ## Runs and fairness -/

/-- `run` is the run from `initial` in which `mover k` makes the `k`-th move. -/
def IsRun (run : ℕ → State) (mover : ℕ → Proc) : Prop :=
  run 0 = initial ∧ ∀ k, run (k + 1) = step (mover k) (run k)

/-- Each process moves infinitely often, including leaving `ncs`.
This stronger condition requires every process to keep requesting entry. -/
def Fair (mover : ℕ → Proc) : Prop := ∀ i k, ∃ k' ≥ k, mover k' = i

/-- Weak fairness of the always-enabled moves outside the noncritical section.
A process that remains outside `ncs` must eventually move. Leaving `ncs` has
no fairness requirement; blocked waiting moves may stutter. -/
def WeakFair (run : ℕ → State) (mover : ℕ → Proc) : Prop :=
  ∀ i k, (∀ t ≥ k, (run t).pc i ≠ .ncs) → ∃ t ≥ k, mover t = i

/-- Scheduling every process infinitely often implies weak fairness outside `ncs`. -/
theorem Fair.weakFair {run : ℕ → State} {mover : ℕ → Proc}
    (h : Fair mover) : WeakFair run mover := fun i k _ => h i k

/-- Scheduled runs are exactly upstream infinite executions with the initial state. -/
theorem isRun_iff_omegaExecution {run : ℕ → State} {mover : ℕ → Proc} :
    IsRun run mover ↔ run 0 = initial ∧
      bakery.OmegaExecution ⟨run⟩ ⟨mover⟩ := Iff.rfl

/-- A scheduled run is also an infinite run of the bakery transition system. -/
theorem IsRun.omegaRun {run : ℕ → State} {mover : ℕ → Proc}
    (h : IsRun run mover) : Cslib.LTS.OmegaRun (lts := bakery) run :=
  Semantics.LTS.omegaRun_of_omegaExecution (isRun_iff_omegaExecution.mp h).2

/-- If `Q` holds at `k` and survives every move of other processes from `k`
on, then it holds at some move of `p` at or after `k`; such a move exists
because `p` moves infinitely often. -/
theorem exists_move_of_stable {mover : ℕ → Proc} {p : Proc} (hfair : ∀ k, ∃ k' ≥ k, mover k' = p)
    {Q : ℕ → Prop} {k : ℕ} (hk : Q k) (hQ : ∀ t ≥ k, Q t → mover t ≠ p → Q (t + 1)) :
    ∃ k' ≥ k, mover k' = p ∧ Q k' := by
  classical
  have hex := hfair k
  let k₁ := Nat.find hex
  have hk₁ : k₁ ≥ k ∧ mover k₁ = p := Nat.find_spec hex
  have hbefore : ∀ d, k + d ≤ k₁ → Q (k + d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hk
    | succ d ih =>
        intro hd
        have hlt : k + d < k₁ := by omega
        have hne : mover (k + d) ≠ p := fun h =>
          Nat.find_min hex hlt ⟨Nat.le_add_right k d, h⟩
        exact hQ _ (Nat.le_add_right k d) (ih (by omega)) hne
  refine ⟨k₁, hk₁.1, hk₁.2, ?_⟩
  have := hbefore (k₁ - k) (by omega)
  rwa [show k + (k₁ - k) = k₁ by omega] at this

/-- If `Q` holds at `k`, keeps `i` outside `ncs`, and survives every move of
other processes from `k` on, then under weak fairness it holds at some move
of `i` at or after `k`. -/
theorem exists_move_of_stable_weakFair {run : ℕ → State} {mover : ℕ → Proc}
    (hf : WeakFair run mover) {i : Proc} {Q : ℕ → Prop} {k : ℕ}
    (hk : Q k) (hactive : ∀ t ≥ k, Q t → (run t).pc i ≠ .ncs)
    (hstable : ∀ t ≥ k, Q t → mover t ≠ i → Q (t + 1)) :
    ∃ t ≥ k, mover t = i ∧ Q t := by
  by_contra h
  have hQ : ∀ t ≥ k, Q t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hk
    | succ t ht ih =>
      apply hstable t ht ih
      intro hm
      exact h ⟨t, ht, hm, ih⟩
  obtain ⟨t, ht, hm⟩ := hf i k (fun t ht => hactive t ht (hQ t ht))
  exact h ⟨t, ht, hm, hQ t ht⟩

/-! ## The other process gets stuck -/

/-- How many moves the other process `i.other` can still make, while `i` waits
with its ticket, before it is stuck at `waitNumber` behind `i`. -/
def waitMeasure (s : State) (i : Proc) : ℕ :=
  match s.pc i.other with
  | .waitNumber => if s.number i < s.number i.other ∨
      (s.number i = s.number i.other ∧ i = .p0 ∧ i.other = .p1) then 0 else 8
  | .waitChoosing => if s.number i < s.number i.other ∨
      (s.number i = s.number i.other ∧ i = .p0 ∧ i.other = .p1) then 1 else 9
  | .doorway => if s.number i < s.number i.other ∨
      (s.number i = s.number i.other ∧ i = .p0 ∧ i.other = .p1) then 2 else 10
  | .write => if s.number i < s.tmp i.other + 1 ∨
      (s.number i = s.tmp i.other + 1 ∧ i = .p0 ∧ i.other = .p1) then 3 else 11
  | .read => 4
  | .ncs => 5
  | .exit => 6
  | .critical => 7

/-- Process `i` waits with ticket `N`, past its doorway. -/
def Waiting (s : State) (i : Proc) (N : ℕ) : Prop :=
  (s.pc i = .waitChoosing ∨ s.pc i = .waitNumber) ∧ s.number i = N ∧ N ≠ 0

theorem waitMeasure_eq_zero {s : State} {i : Proc} (h : waitMeasure s i = 0) :
    s.pc i.other = .waitNumber ∧ Before s i i.other := by
  unfold waitMeasure at h
  split at h <;> (try split at h) <;> simp_all [Before]

theorem step_self_of_waiting {s : State} {i : Proc}
    (h : s.pc i = .waitChoosing ∨ s.pc i = .waitNumber) :
    (step i s).number = s.number ∧ (step i s).tmp = s.tmp ∧ (step i s).choosing = s.choosing := by
  unfold step
  rcases h with h | h <;> rw [h] <;> simp only <;> split <;> exact ⟨rfl, rfl, rfl⟩

/-- The measure depends only on the other process's program counter, the
tickets, and the registers. -/
theorem waitMeasure_congr {s t : State} {i : Proc} (hpc : t.pc i.other = s.pc i.other)
    (hnum : t.number = s.number) (htmp : t.tmp = s.tmp) : waitMeasure t i = waitMeasure s i := by
  obtain ⟨tpc, tch, tnum, ttmp⟩ := t
  obtain ⟨spc, sch, snum, stmp⟩ := s
  simp only at hpc hnum htmp
  subst hnum htmp
  unfold waitMeasure
  simp only [hpc]

/-- A move of a waiting `i` does not change the measure. -/
theorem waitMeasure_step_self {s : State} {i : Proc}
    (h : s.pc i = .waitChoosing ∨ s.pc i = .waitNumber) :
    waitMeasure (step i s) i = waitMeasure s i := by
  obtain ⟨hnum, htmp, -⟩ := step_self_of_waiting h
  exact waitMeasure_congr (step_pc_of_ne (i := i.other) (j := i) (Proc.ne_other i) s) hnum htmp

/-- While `i` waits with ticket `N` (`Waiting s i N`) and is not choosing,
a move of the other process decreases the measure, or leaves it at zero. -/
theorem waitMeasure_step_other {s : State} {i : Proc} {N : ℕ} (hw : Waiting s i N)
    (hc : s.choosing i = false) :
    waitMeasure (step i.other s) i < waitMeasure s i ∨
      (waitMeasure (step i.other s) i = 0 ∧ waitMeasure s i = 0) := by
  obtain ⟨-, hN, hN0⟩ := hw
  have hne : i.other ≠ i := Proc.other_ne i
  cases hpc : s.pc i.other with
  | read =>
      left
      simp [step, hpc, waitMeasure]
  | write =>
      left
      simp only [step, hpc, waitMeasure, Function.update_self, Function.update_of_ne hne.symm]
      split <;> simp
  | doorway =>
      left
      simp only [step, hpc, waitMeasure, Function.update_self]
      split <;> simp
  | waitChoosing =>
      left
      simp only [step, hpc, Proc.other_other, hc, Bool.false_eq_true, ite_false, waitMeasure,
        Function.update_self]
      split <;> simp
  | waitNumber =>
      by_cases hb : Before s i i.other
      · right
        have hnb : ¬ CanEnter s i.other := by
          simp only [CanEnter, Proc.other_other, hN, hN0, false_or]
          exact Before.not_symm (Ne.symm hne) hb
        have hb' : s.number i < s.number i.other ∨
            (s.number i = s.number i.other ∧ i = .p0 ∧ i.other = .p1) := hb
        simp [step, hpc, hnb, waitMeasure, hb']
      · left
        have hcan : CanEnter s i.other := by
          simp only [CanEnter, Proc.other_other]
          exact Or.inr (Before.of_not (Ne.symm hne) hb)
        have hb' : ¬ (s.number i < s.number i.other ∨
            (s.number i = s.number i.other ∧ i = .p0 ∧ i.other = .p1)) := hb
        simp only [step, hpc, hcan, ite_true, waitMeasure, Function.update_self, hb', ite_false]
        omega
  | critical => left; simp [step, hpc, waitMeasure]
  | exit => left; simp [step, hpc, waitMeasure]
  | ncs => left; simp [step, hpc, waitMeasure]

/-! ## Starvation freedom -/

section Liveness

variable {run : ℕ → State} {mover : ℕ → Proc}

theorem IsRun.inv (hrun : IsRun run mover) (k : ℕ) : Inv (run k) := by
  induction k with
  | zero => rw [hrun.1]; exact inv_initial
  | succ k ih => rw [hrun.2 k]; exact inv_step ih

theorem IsRun.pc_succ_of_ne (hrun : IsRun run mover) {i : Proc} {t : ℕ} (h : mover t ≠ i) :
    (run (t + 1)).pc i = (run t).pc i := by
  rw [hrun.2 t]; exact step_pc_of_ne h _

/-- Moves left in the doorway. -/
def doorDist : PC → ℕ
  | .read => 3
  | .write => 2
  | .doorway => 1
  | _ => 0

/-- On a run under `Fair`, a process in its doorway (`read`, `write` or
`doorway`) reaches `waitChoosing`. -/
theorem reach_waitChoosing (hrun : IsRun run mover) (hfair : Fair mover) {i : Proc} :
    ∀ n k, doorDist ((run k).pc i) = n → 0 < n →
      ∃ k' ≥ k, (run k').pc i = .waitChoosing := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hn hpos
    obtain ⟨k₁, hk₁, hmove, hpc⟩ := exists_move_of_stable (hfair i) (Q := fun t =>
      (run t).pc i = (run k).pc i) rfl fun t _ ht hne => (hrun.pc_succ_of_ne hne).trans ht
    have hstep : (run (k₁ + 1)).pc i = (step i (run k₁)).pc i := by rw [hrun.2 k₁, hmove]
    cases hcur : (run k).pc i with
    | read =>
        have hn3 : n = 3 := by rw [← hn, hcur]; rfl
        have : (run (k₁ + 1)).pc i = .write := by simp [hstep, step, hpc, hcur]
        obtain ⟨k', hk', h⟩ := ih 2 (by omega) (k₁ + 1) (by simp [this, doorDist]) (by decide)
        exact ⟨k', by omega, h⟩
    | write =>
        have hn2 : n = 2 := by rw [← hn, hcur]; rfl
        have : (run (k₁ + 1)).pc i = .doorway := by simp [hstep, step, hpc, hcur]
        obtain ⟨k', hk', h⟩ := ih 1 (by omega) (k₁ + 1) (by simp [this, doorDist]) (by decide)
        exact ⟨k', by omega, h⟩
    | doorway =>
        exact ⟨k₁ + 1, by omega, by simp [hstep, step, hpc, hcur]⟩
    | _ => simp_all [doorDist]

/-- In a state satisfying `Inv`, a waiting process is not choosing. -/
theorem choosing_eq_false_of_waiting {s : State} {i : Proc} (hinv : Inv s)
    (h : s.pc i = .waitChoosing ∨ s.pc i = .waitNumber) : s.choosing i = false := by
  have := hinv.choosing i
  rcases h with h | h <;> simp_all [Choosing]

/-- On a run under `Fair`, a waiting process reaches its critical section. -/
theorem waiting_reaches_critical (hrun : IsRun run mover) (hfair : Fair mover) {i : Proc}
    {k : ℕ} (hw : (run k).pc i = .waitChoosing ∨ (run k).pc i = .waitNumber) :
    ∃ k' ≥ k, (run k').pc i = .critical := by
  by_contra hnot
  push Not at hnot
  have hN0 : (run k).number i ≠ 0 :=
    ((hrun.inv k).holding i).mpr (by rcases hw with h | h <;> simp [Holding, h])
  obtain ⟨N, hN⟩ : ∃ N, (run k).number i = N := ⟨_, rfl⟩
  rw [hN] at hN0
  -- `i` keeps waiting with ticket `N`
  have hW : ∀ t ≥ k, Waiting (run t) i N := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨hw, hN, hN0⟩
    | succ t ht ih =>
        obtain ⟨hpc, hnum, -⟩ := ih
        refine ⟨?_, ?_, hN0⟩
        · by_cases hm : mover t = i
          · have hcrit := hnot (t + 1) (by omega)
            rw [hrun.2 t, hm] at hcrit ⊢
            rcases hpc with h | h
            · unfold step; rw [h]; simp only; split <;> simp [h]
            · by_cases hcan : CanEnter (run t) i
              · simp [step, h, hcan] at hcrit
              · simp [step, h, hcan]
          · rw [hrun.pc_succ_of_ne hm]; exact hpc
        · by_cases hm : mover t = i
          · rw [hrun.2 t, hm, (step_self_of_waiting hpc).1]; exact hnum
          · rw [hrun.2 t, step_number_of_ne hm]; exact hnum
  have hother : ∀ t, mover t ≠ i → mover t = i.other := fun t hm =>
    (Proc.eq_or_eq_other i (mover t)).resolve_left hm
  -- the measure never increases, and drops at the other process's moves until zero
  have hmono : ∀ t ≥ k, waitMeasure (run (t + 1)) i ≤ waitMeasure (run t) i := by
    intro t ht
    rw [hrun.2 t]
    by_cases hm : mover t = i
    · rw [hm, waitMeasure_step_self (hW t ht).1]
    · rw [hother t hm]
      rcases waitMeasure_step_other (hW t ht)
        (choosing_eq_false_of_waiting (hrun.inv t) (hW t ht).1) with h | ⟨h, -⟩ <;> omega
  have hzero : ∀ n t, t ≥ k → waitMeasure (run t) i = n →
      ∃ t' ≥ t, waitMeasure (run t') i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t ht hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact ⟨t, le_rfl, hn⟩
      obtain ⟨t₁, ht₁, hmove, hle⟩ := exists_move_of_stable (hfair i.other)
        (Q := fun u => waitMeasure (run u) i ≤ n) hn.le
        fun u hu hq _ => (hmono u (by omega)).trans hq
      have hdrop := waitMeasure_step_other (hW t₁ (by omega))
        (choosing_eq_false_of_waiting (hrun.inv t₁) (hW t₁ (by omega)).1)
      rw [← hmove, ← hrun.2 t₁] at hdrop
      rcases hdrop with hlt | ⟨hz, -⟩
      · obtain ⟨t', ht', h⟩ := ih _ (by omega) (t₁ + 1) (by omega) rfl
        exact ⟨t', by omega, h⟩
      · exact ⟨t₁ + 1, by omega, hz⟩
  obtain ⟨k₁, hk₁, hz⟩ := hzero _ k le_rfl rfl
  have hstuck : ∀ t ≥ k₁, waitMeasure (run t) i = 0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hz
    | succ t ht ih => exact Nat.le_zero.mp ((hmono t (by omega)).trans ih.le)
  -- while the other process is stuck behind `i`, two moves of `i` let it in
  have henter : ∀ t ≥ k₁, (run t).pc i = .waitNumber → mover t = i → False := by
    intro t ht hpc hm
    obtain ⟨-, hb⟩ := waitMeasure_eq_zero (hstuck t ht)
    have hcan : CanEnter (run t) i := Or.inr hb
    have := hnot (t + 1) (by omega)
    rw [hrun.2 t, hm] at this
    simp [step, hpc, hcan] at this
  obtain ⟨k₂, hk₂, hm₂, -⟩ := exists_move_of_stable (hfair i) (Q := fun _ => True) trivial
    (k := k₁) fun _ _ _ _ => trivial
  rcases (hW k₂ (by omega)).1 with hpc | hpc
  · -- `waitChoosing`: the other process is not choosing, so `i` moves on
    obtain ⟨hj, -⟩ := waitMeasure_eq_zero (hstuck k₂ hk₂)
    have hcj : (run k₂).choosing i.other = false :=
      choosing_eq_false_of_waiting (hrun.inv k₂) (Or.inr hj)
    have hnext : (run (k₂ + 1)).pc i = .waitNumber := by
      rw [hrun.2 k₂, hm₂]; simp [step, hpc, hcj]
    obtain ⟨k₃, hk₃, hm₃, hpc₃⟩ := exists_move_of_stable (hfair i)
      (Q := fun u => (run u).pc i = .waitNumber) hnext
      fun u _ hq hne => (hrun.pc_succ_of_ne hne).trans hq
    exact henter k₃ (by omega) hpc₃ hm₃
  · exact henter k₂ hk₂ hpc hm₂

/-- A doorway process reaches the waiting phase under weak fairness outside `ncs`. -/
theorem reach_waitChoosing_weakFair (hrun : IsRun run mover)
    (hf : WeakFair run mover) {i : Proc} {k : ℕ}
    (h : (run k).pc i = .read ∨ (run k).pc i = .write ∨ (run k).pc i = .doorway) :
    ∃ t ≥ k, (run t).pc i = .waitChoosing := by
  have next {t : ℕ} {pc : PC} (hp : (run t).pc i = pc) (ha : pc ≠ .ncs) :
      ∃ u ≥ t, mover u = i ∧ (run u).pc i = pc :=
    exists_move_of_stable_weakFair hf hp
      (fun u _ hu => by rw [hu]; exact ha)
      (fun u _ hu hne => (hrun.pc_succ_of_ne hne).trans hu)
  have doorway {t : ℕ} (hp : (run t).pc i = .doorway) :
      ∃ u ≥ t, (run u).pc i = .waitChoosing := by
    obtain ⟨u, hu, hm, hp⟩ := next hp (by decide)
    refine ⟨u + 1, by omega, ?_⟩
    rw [hrun.2 u, hm]
    simp only [step, hp, Function.update_self]
  have write {t : ℕ} (hp : (run t).pc i = .write) :
      ∃ u ≥ t, (run u).pc i = .waitChoosing := by
    obtain ⟨u, hu, hm, hp⟩ := next hp (by decide)
    have hd : (run (u + 1)).pc i = .doorway := by
      rw [hrun.2 u, hm]
      simp only [step, hp, Function.update_self]
    obtain ⟨v, hv, hpc⟩ := doorway hd
    exact ⟨v, by omega, hpc⟩
  rcases h with hp | hp | hp
  · obtain ⟨u, hu, hm, hp⟩ := next hp (by decide)
    have hw : (run (u + 1)).pc i = .write := by
      rw [hrun.2 u, hm]
      simp only [step, hp, Function.update_self]
    obtain ⟨v, hv, hpc⟩ := write hw
    exact ⟨v, by omega, hpc⟩
  · exact write hp
  · exact doorway hp

/-- A waiting process reaches its critical section under weak fairness outside `ncs`,
even when the other process stops in its noncritical section. -/
theorem waiting_reaches_critical_weakFair (hrun : IsRun run mover)
    (hf : WeakFair run mover) {i : Proc} {k : ℕ}
    (hw : (run k).pc i = .waitChoosing ∨ (run k).pc i = .waitNumber) :
    ∃ t ≥ k, (run t).pc i = .critical := by
  by_contra hnot
  push Not at hnot
  have waiting : ∀ t ≥ k,
      (run t).pc i = .waitChoosing ∨ (run t).pc i = .waitNumber := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hw
    | succ t ht ih =>
      by_cases hm : mover t = i
      · rcases ih with hp | hp
        · rw [hrun.2 t, hm]
          simp only [step, hp]
          split
          · exact Or.inl hp
          · exact Or.inr (by simp)
        · by_cases he : CanEnter (run t) i
          · have hc : (run (t + 1)).pc i = .critical := by
              rw [hrun.2 t, hm]
              simp only [step, hp, he, ite_true, Function.update_self]
            exact False.elim (hnot (t + 1) (by omega) hc)
          · rw [hrun.2 t, hm]
            exact Or.inr (by simp only [step, hp, he, ite_false])
      · rw [hrun.pc_succ_of_ne hm]
        exact ih
  have hi : ∀ b, ∃ t ≥ b, mover t = i := by
    intro b
    obtain ⟨t, ht, hm⟩ := hf i (max k b) (fun t ht => by
      rcases waiting t (by omega) with hp | hp <;> simp [hp])
    exact ⟨t, by omega, hm⟩
  by_cases hj : ∀ b, ∃ t ≥ b, mover t = i.other
  · have hfair : Fair mover := by
      intro p b
      rcases Proc.eq_or_eq_other i p with rfl | rfl
      · exact hi b
      · exact hj b
    obtain ⟨t, ht, hc⟩ := waiting_reaches_critical hrun hfair hw
    exact hnot t ht hc
  · push Not at hj
    obtain ⟨b, hb⟩ := hj
    have hpeer : ∀ t ≥ b, (run t).pc i.other = (run b).pc i.other := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t ht ih => exact (hrun.pc_succ_of_ne (hb t ht)).trans ih
    have hncs : (run b).pc i.other = .ncs := by
      by_contra ha
      obtain ⟨t, ht, hm⟩ := hf i.other b (fun t ht => by rw [hpeer t ht]; exact ha)
      exact hb t ht hm
    have idle (t : ℕ) (ht : b ≤ t) :
        (run t).choosing i.other = false ∧ (run t).number i.other = 0 := by
      have hp : (run t).pc i.other = .ncs := (hpeer t ht).trans hncs
      constructor
      · have hc := (hrun.inv t).choosing i.other
        simpa [Choosing, hp] using hc
      · have hn := (hrun.inv t).holding i.other
        simpa [Holding, hp] using hn
    have moves (t : ℕ) (ht : b ≤ t) : mover t = i :=
      (Proc.eq_or_eq_other i (mover t)).resolve_right (hb t ht)
    let t := max k b
    rcases waiting t (by dsimp [t]; omega) with hp | hp
    · have hn : (run (t + 1)).pc i = .waitNumber := by
        rw [hrun.2 t, moves t (by dsimp [t]; omega)]
        simp only [step, hp, (idle t (by dsimp [t]; omega)).1,
          Bool.false_eq_true, ite_false, Function.update_self]
      have he : CanEnter (run (t + 1)) i :=
        Or.inl (idle (t + 1) (by dsimp [t]; omega)).2
      have hc : (run (t + 1 + 1)).pc i = .critical := by
        rw [hrun.2 (t + 1), moves (t + 1) (by dsimp [t]; omega)]
        simp only [step, hn, he, ite_true, Function.update_self]
      exact hnot (t + 1 + 1) (by dsimp [t]; omega) hc
    · have he : CanEnter (run t) i := Or.inl (idle t (by dsimp [t]; omega)).2
      have hc : (run (t + 1)).pc i = .critical := by
        rw [hrun.2 t, moves t (by dsimp [t]; omega)]
        simp only [step, hp, he, ite_true, Function.update_self]
      exact hnot (t + 1) (by dsimp [t]; omega) hc

/-- A process requesting entry reaches its critical section under weak fairness of
moves outside `ncs`. Other processes need not keep requesting entry. -/
theorem bakery_starvation_free_of_weakFair (hrun : IsRun run mover)
    (hf : WeakFair run mover) {i : Proc} {k : ℕ}
    (h : (run k).pc i = .read ∨ (run k).pc i = .write ∨ (run k).pc i = .doorway ∨
      (run k).pc i = .waitChoosing ∨ (run k).pc i = .waitNumber) :
    ∃ t ≥ k, (run t).pc i = .critical := by
  have doorway (hd : (run k).pc i = .read ∨ (run k).pc i = .write ∨
      (run k).pc i = .doorway) : ∃ t ≥ k, (run t).pc i = .critical := by
    obtain ⟨t, ht, hw⟩ := reach_waitChoosing_weakFair hrun hf hd
    obtain ⟨u, hu, hc⟩ := waiting_reaches_critical_weakFair hrun hf (Or.inl hw)
    exact ⟨u, by omega, hc⟩
  rcases h with hp | hp | hp | hp
  · exact doorway (Or.inl hp)
  · exact doorway (Or.inr (Or.inl hp))
  · exact doorway (Or.inr (Or.inr hp))
  · exact waiting_reaches_critical_weakFair hrun hf hp

/-- On a run under `Fair`, a process requesting entry (at `read`, `write`,
`doorway`, `waitChoosing` or `waitNumber`) reaches its critical section.
`Fair` requires every process to keep requesting entry; use
`bakery_starvation_free_of_weakFair` when a process may stay in `ncs`. -/
theorem bakery_starvation_free (hrun : IsRun run mover) (hfair : Fair mover) {i : Proc}
    {k : ℕ} (h : (run k).pc i = .read ∨ (run k).pc i = .write ∨ (run k).pc i = .doorway ∨
      (run k).pc i = .waitChoosing ∨ (run k).pc i = .waitNumber) :
    ∃ k' ≥ k, (run k').pc i = .critical := by
  rcases h with h | h | h | h
  · obtain ⟨k', hk', hw⟩ := reach_waitChoosing (i := i) hrun hfair 3 k
      (by simp [h, doorDist]) (by decide)
    obtain ⟨k'', hk'', hc⟩ := waiting_reaches_critical hrun hfair (Or.inl hw)
    exact ⟨k'', by omega, hc⟩
  · obtain ⟨k', hk', hw⟩ := reach_waitChoosing (i := i) hrun hfair 2 k
      (by simp [h, doorDist]) (by decide)
    obtain ⟨k'', hk'', hc⟩ := waiting_reaches_critical hrun hfair (Or.inl hw)
    exact ⟨k'', by omega, hc⟩
  · obtain ⟨k', hk', hw⟩ := reach_waitChoosing (i := i) hrun hfair 1 k
      (by simp [h, doorDist]) (by decide)
    obtain ⟨k'', hk'', hc⟩ := waiting_reaches_critical hrun hfair (Or.inl hw)
    exact ⟨k'', by omega, hc⟩
  · exact waiting_reaches_critical hrun hfair h

/-- Each process enters its critical section infinitely often under `Fair`.
The assumption forces every process to keep leaving `ncs`; this conclusion is
not claimed under weak fairness outside `ncs`. -/
theorem bakery_critical_infinitely_often (hrun : IsRun run mover) (hfair : Fair mover)
    (i : Proc) (k : ℕ) : ∃ k' ≥ k, (run k').pc i = .critical := by
  -- from `ncs`, `critical` or `exit`, the next moves of `i` lead to `read`
  have hstable : ∀ u, mover u ≠ i → (run (u + 1)).pc i = (run u).pc i :=
    fun u hne => hrun.pc_succ_of_ne hne
  have hnext : ∀ t, ∃ t' ≥ t, mover t' = i ∧ (run t').pc i = (run t).pc i := fun t =>
    exists_move_of_stable (hfair i) (Q := fun u => (run u).pc i = (run t).pc i) rfl
      fun u _ hq hne => (hstable u hne).trans hq
  have hread : ∀ t, (run t).pc i = .ncs → ∃ t' ≥ t, (run t').pc i = .read := by
    intro t ht
    obtain ⟨t', ht', hm, hpc⟩ := hnext t
    refine ⟨t' + 1, by omega, ?_⟩
    rw [hrun.2 t', hm]; simp [step, hpc, ht]
  cases hcur : (run k).pc i with
  | critical => exact ⟨k, le_rfl, hcur⟩
  | exit =>
      obtain ⟨t', ht', hm, hpc⟩ := hnext k
      have hncs : (run (t' + 1)).pc i = .ncs := by
        rw [hrun.2 t', hm]; simp [step, hpc, hcur]
      obtain ⟨t'', ht'', hr⟩ := hread _ hncs
      obtain ⟨k', hk', hc⟩ := bakery_starvation_free hrun hfair (Or.inl hr)
      exact ⟨k', by omega, hc⟩
  | ncs =>
      obtain ⟨t'', ht'', hr⟩ := hread _ hcur
      obtain ⟨k', hk', hc⟩ := bakery_starvation_free hrun hfair (Or.inl hr)
      exact ⟨k', by omega, hc⟩
  | read => exact bakery_starvation_free hrun hfair (Or.inl hcur)
  | write => exact bakery_starvation_free hrun hfair (Or.inr (Or.inl hcur))
  | doorway => exact bakery_starvation_free hrun hfair (Or.inr (Or.inr (Or.inl hcur)))
  | waitChoosing => exact bakery_starvation_free hrun hfair (Or.inr (Or.inr (Or.inr (Or.inl hcur))))
  | waitNumber => exact bakery_starvation_free hrun hfair (Or.inr (Or.inr (Or.inr (Or.inr hcur))))

end Liveness

end Cslib.Algorithms.Concurrency.Bakery
