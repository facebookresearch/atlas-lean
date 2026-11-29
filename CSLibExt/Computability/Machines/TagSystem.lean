/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Tag systems and cyclic tag systems

A tag system consumes a fixed positive number of symbols from the front of a finite word.
Only the first consumed symbol selects the word to append. A cyclic tag system consumes one
bit and advances through a nonempty list of appendants, using the current appendant on `true`
(Y) and skipping it on `false` (N). `Cslib.TagSystem.step` gives both rules on their
respective configurations. A missing transition is distinct from one producing an empty tape.

Source: M. Cook, *Universality in Elementary Cellular Automata*, Complex Systems **15** (2004),
[§§2.1–2.2, pp. 4 and 7](https://content.wolfram.com/sites/13/2023/02/15-1-1.pdf).
-/

@[expose] public section

namespace Cslib

/-- A tag machine indexed by its configuration type. For an ordinary machine the configuration
is just a word over its finite alphabet. For a cyclic machine the first appendant and list of
remaining appendants specify a nonempty period; its configuration also records the phase. -/
inductive TagSystem : Type → Type 1 where
  | ordinary {Γ : Type} [Finite Γ] (p : ℕ) (positive : 0 < p) (table : Γ → List Γ) :
      TagSystem (List Γ)
  | cyclic (first : List Bool) (rest : List (List Bool)) :
      TagSystem (Fin (rest.length + 1) × List Bool)

namespace TagSystem

/-- Advance one position in a nonempty cycle, wrapping the final position back to zero. -/
def nextPhase {n : ℕ} (j : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(j.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- One step of an ordinary or cyclic tag system. An ordinary step deletes exactly `p` original
symbols and appends the word selected by the first. A cyclic step consumes one bit, appends
at the current phase only on Y (`true`), and advances the phase on either bit. `none` means
that not enough symbols remain for a step. -/
def step : {σ : Type} → TagSystem σ → σ → Option σ
  | _, @TagSystem.ordinary _ _ p _ table, a :: u =>
    if p ≤ u.length + 1 then some ((a :: u).drop p ++ table a) else none
  | _, @TagSystem.ordinary _ _ _ _ _, [] => none
  | _, .cyclic first rest, (j, b :: u) =>
    some (nextPhase j, if b then u ++ (first :: rest).get j else u)
  | _, .cyclic .., (_, []) => none

section Ordinary

variable {Γ : Type} [Finite Γ] {p : ℕ} (hp : 0 < p) (table : Γ → List Γ)

/-- A successful ordinary step splits the *original* tape into a deleted block of length `p`
and the untouched suffix. Only the head of the block determines what is appended. -/
theorem step_ordinary_iff {w v : List Γ} :
    (ordinary p hp table).step w = some v ↔
      ∃ a middle suffix, w = a :: (middle ++ suffix) ∧ middle.length + 1 = p ∧
        v = suffix ++ table a := by
  cases w with
  | nil => simp [step]
  | cons a u =>
    constructor
    · intro h
      simp only [step] at h
      split at h
      next hlen =>
        refine ⟨a, u.take (p - 1), u.drop (p - 1), by simp, ?_, ?_⟩
        · rw [List.length_take, Nat.min_eq_left (by omega)]
          omega
        · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
          simpa using (Option.some.inj h).symm
      next => contradiction
    · rintro ⟨b, middle, suffix, heq, rfl, rfl⟩
      cases heq
      simp [step]

/-- An ordinary machine is stopped precisely on tapes shorter than its deletion number. -/
theorem step_ordinary_eq_none_iff (w : List Γ) :
    (ordinary p hp table).step w = none ↔ w.length < p := by
  cases w with
  | nil => simpa [step] using hp
  | cons a u => simp [step]

/-- The deletion-two rule reads `a`, not `b` or the first symbol left in `u`. -/
@[simp] theorem step_ordinary_two (table : Γ → List Γ) (a b : Γ) (u : List Γ) :
    (ordinary 2 (by decide) table).step (a :: b :: u) = some (u ++ table a) := by
  simp [step]

end Ordinary

section Cyclic

variable (first : List Bool) (rest : List (List Bool)) (j : Fin (rest.length + 1))

/-- A Y appends the word at the current phase, then advances. -/
@[simp] theorem step_cyclic_yes (u : List Bool) :
    (cyclic first rest).step (j, true :: u) =
      some (nextPhase j, u ++ (first :: rest).get j) := rfl

/-- An N skips even a nonempty appendant, but still advances. -/
@[simp] theorem step_cyclic_no (u : List Bool) :
    (cyclic first rest).step (j, false :: u) = some (nextPhase j, u) := rfl

/-- The cyclic machine stops exactly when its tape is empty, at any phase. -/
@[simp] theorem step_cyclic_eq_none_iff (w : List Bool) :
    (cyclic first rest).step (j, w) = none ↔ w = [] := by
  cases w <;> simp [step]

end Cyclic

/-- Execute exactly `n` steps. The result is absent if the tape runs short before step `n`. -/
def run {σ : Type} (M : TagSystem σ) (n : ℕ) (x : σ) : Option σ :=
  (fun s : Option σ => s.bind M.step)^[n] (some x)

/-- Extend a run by one step without restarting it from the initial tape. -/
theorem run_succ {σ : Type} (M : TagSystem σ) (n : ℕ) (x : σ) :
    M.run (n + 1) x = (M.run n x).bind M.step :=
  Function.iterate_succ_apply' _ _ _

/-- Splitting finite replay at time `n` neither loses a live configuration nor revives a run
that already stopped. -/
theorem run_add {σ : Type} (M : TagSystem σ) (n k : ℕ) (x : σ) :
    M.run (n + k) x = (M.run n x).bind (M.run k) := by
  induction k with
  | zero => cases M.run n x <;> rfl
  | succ k ih =>
    rw [Nat.add_succ, run_succ, ih]
    cases M.run n x with
    | none => rfl
    | some z => exact (M.run_succ k z).symm

/-- Executable replay returns exactly the endpoints of CSLib's exact-length step relation. -/
theorem run_eq_some_iff {σ : Type} (M : TagSystem σ) (n : ℕ) (x y : σ) :
    M.run n x = some y ↔ Relation.RelatesInSteps (fun s t => M.step s = some t) x y n := by
  induction n generalizing y with
  | zero => simp [run]
  | succ n ih =>
    rw [Relation.RelatesInSteps.succ_iff, run_succ]
    simp only [Option.bind_eq_some_iff, ih]

/-- After `n` successful cyclic steps, the phase is the initial phase plus `n` modulo the
period. In particular, starting at phase zero schedules appendant `n` modulo the period. -/
theorem phase_of_run {first : List Bool} {rest : List (List Bool)} {n : ℕ}
    {x y : Fin (rest.length + 1) × List Bool} (h : (cyclic first rest).run n x = some y) :
    y.1.val = (x.1.val + n) % (rest.length + 1) := by
  induction n generalizing y with
  | zero =>
    change some x = some y at h
    obtain rfl := Option.some.inj h
    simp [Nat.mod_eq_of_lt x.1.isLt]
  | succ n ih =>
    rw [run_succ, Option.bind_eq_some_iff] at h
    obtain ⟨⟨j, w⟩, hj, hy⟩ := h
    cases w with
    | nil => contradiction
    | cons b u =>
      obtain rfl := (Option.some.inj hy).symm
      change (j.val + 1) % _ = _
      have heq : j.val = _ := ih hj
      rw [heq, Nat.mod_add_mod, Nat.add_assoc]

/-- The number of symbols consumed at each successful step. -/
def deletionNumber {σ : Type} (M : TagSystem σ) : ℕ :=
  match M with
  | @TagSystem.ordinary _ _ p _ _ => p
  | .cyclic .. => 1

/-- The length of the tape, excluding the cyclic control state. -/
def tapeLength : {σ : Type} → TagSystem σ → σ → ℕ
  | _, @TagSystem.ordinary _ _ _ _ _, w => w.length
  | _, .cyclic .., (_, w) => w.length

/-- Length of the appendant selected by the front symbol and, for a cyclic machine, the phase.
An empty tape selects nothing. Only selections made in successful steps count towards a run. -/
def selectedLength : {σ : Type} → TagSystem σ → σ → ℕ
  | _, @TagSystem.ordinary _ _ _ _ table, a :: _ => (table a).length
  | _, @TagSystem.ordinary _ _ _ _ _, [] => 0
  | _, .cyclic first rest, (j, true :: _) => ((first :: rest).get j).length
  | _, .cyclic .., _ => 0

/-- The next step is undefined exactly when the current tape is too short. -/
theorem step_eq_none_iff {σ : Type} (M : TagSystem σ) (x : σ) :
    M.step x = none ↔ M.tapeLength x < M.deletionNumber := by
  cases M with
  | ordinary p hp table => exact step_ordinary_eq_none_iff hp table x
  | cyclic first rest =>
    rcases x with ⟨j, w⟩
    simp [tapeLength, deletionNumber]

/-- Each successful step pays the deletion cost out of the original tape, and adds exactly the
selected appendant's length. The balance is stated without truncated subtraction. -/
theorem length_of_step {σ : Type} (M : TagSystem σ) {x y : σ} (h : M.step x = some y) :
    M.tapeLength y + M.deletionNumber = M.tapeLength x + M.selectedLength x := by
  cases M with
  | ordinary p hp table =>
    obtain ⟨a, u, v, rfl, rfl, rfl⟩ := (step_ordinary_iff hp table).mp h
    simp [tapeLength, deletionNumber, selectedLength]
    omega
  | cyclic first rest =>
    rcases x with ⟨j, w⟩
    cases w with
    | nil => contradiction
    | cons b u =>
      cases b <;> obtain rfl := (Option.some.inj h).symm
      all_goals simp [tapeLength, deletionNumber, selectedLength]
      omega

/-- Over a successful finite run, final length plus total deletions equals initial length plus
the sum of the lengths selected at the preceding configurations. -/
theorem length_of_run {σ : Type} (M : TagSystem σ) {n : ℕ} {x y : σ}
    (h : M.run n x = some y) :
    M.tapeLength y + n * M.deletionNumber = M.tapeLength x +
      ∑ i ∈ Finset.range n, (M.run i x).elim 0 M.selectedLength := by
  induction n generalizing y with
  | zero =>
    change some x = some y at h
    obtain rfl := Option.some.inj h
    simp
  | succ n ih =>
    rw [run_succ, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, hy⟩ := h
    have hprev := ih hz
    have hlast := M.length_of_step hy
    rw [Nat.succ_mul, Finset.sum_range_succ, hz]
    simp only [Option.elim_some]
    omega

end TagSystem
end Cslib
