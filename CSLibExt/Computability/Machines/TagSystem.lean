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
(Y) and skipping it on `false` (N). `Cslib.TagSystem.step` and `Cslib.CyclicTagSystem.step` give
the two rules, and `Cslib.runSteps` replays any partial step function for a fixed number of steps.
A missing transition is distinct from one producing an empty tape.

Source: M. Cook, *Universality in Elementary Cellular Automata*, Complex Systems **15** (2004),
[§§2.1–2.2, pp. 4 and 7](https://content.wolfram.com/sites/13/2023/02/15-1-1.pdf).
-/

@[expose] public section

namespace Cslib

/-! ### Replay of a partial step function -/

section Replay

variable {σ : Type*} (f : σ → Option σ)

/-- Execute exactly `n` steps of a partial step function. The result is absent if a step is
undefined before step `n`. -/
def runSteps (n : ℕ) (x : σ) : Option σ :=
  (fun s : Option σ => s.bind f)^[n] (some x)

/-- Extend a run by one step without restarting it from the initial configuration. -/
theorem runSteps_succ (n : ℕ) (x : σ) :
    runSteps f (n + 1) x = (runSteps f n x).bind f :=
  Function.iterate_succ_apply' _ _ _

/-- Splitting finite replay at time `n` neither loses a live configuration nor revives a run
that already stopped. -/
theorem runSteps_add (n k : ℕ) (x : σ) :
    runSteps f (n + k) x = (runSteps f n x).bind (runSteps f k) := by
  induction k with
  | zero => cases runSteps f n x <;> rfl
  | succ k ih =>
    rw [Nat.add_succ, runSteps_succ, ih]
    cases runSteps f n x with
    | none => rfl
    | some z => exact (runSteps_succ f k z).symm

/-- Executable replay returns exactly the endpoints of CSLib's exact-length step relation. -/
theorem runSteps_eq_some_iff (n : ℕ) (x y : σ) :
    runSteps f n x = some y ↔ Relation.RelatesInSteps (fun s t => f s = some t) x y n := by
  induction n generalizing y with
  | zero => simp [runSteps]
  | succ n ih =>
    rw [Relation.RelatesInSteps.succ_iff, runSteps_succ]
    simp only [Option.bind_eq_some_iff, ih]

/-- If each successful step deletes `d` and adds `sel x` to the length `len x`, then over a
successful finite run the final length plus total deletions equals the initial length plus the
amounts added at the preceding configurations. -/
theorem length_of_runSteps (len sel : σ → ℕ) (d : ℕ)
    (hstep : ∀ {x y : σ}, f x = some y → len y + d = len x + sel x) {n : ℕ} {x y : σ}
    (h : runSteps f n x = some y) :
    len y + n * d = len x + ∑ i ∈ Finset.range n, (runSteps f i x).elim 0 sel := by
  induction n generalizing y with
  | zero =>
    change some x = some y at h
    obtain rfl := Option.some.inj h
    simp
  | succ n ih =>
    rw [runSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, hy⟩ := h
    have hprev := ih hz
    have hlast := hstep hy
    rw [Nat.succ_mul, Finset.sum_range_succ, hz]
    simp only [Option.elim_some]
    omega

end Replay

/-! ### Ordinary tag systems -/

/-- A tag system over a finite alphabet `Γ`: a positive deletion number and, for each symbol, the
word appended when that symbol is at the front. Its configurations are words over `Γ`. -/
structure TagSystem (Γ : Type*) [Finite Γ] where
  /-- The number of symbols deleted from the front of the word at each step. -/
  deletion : ℕ
  /-- Each step deletes at least one symbol. -/
  deletion_pos : 0 < deletion
  /-- The word appended when a symbol is at the front. -/
  appendant : Γ → List Γ

namespace TagSystem

variable {Γ : Type*} [Finite Γ] (T : TagSystem Γ)

/-- One step of a tag system: delete exactly `T.deletion` original symbols and append the word
selected by the first. `none` means that fewer than `T.deletion` symbols remain. -/
def step : List Γ → Option (List Γ)
  | a :: u => if T.deletion ≤ u.length + 1 then some ((a :: u).drop T.deletion ++ T.appendant a)
      else none
  | [] => none

/-- A successful step splits the *original* tape into a deleted block of length `T.deletion`
and the untouched suffix. Only the head of the block determines what is appended. -/
theorem step_eq_some_iff {w v : List Γ} :
    T.step w = some v ↔
      ∃ a middle suffix, w = a :: (middle ++ suffix) ∧ middle.length + 1 = T.deletion ∧
        v = suffix ++ T.appendant a := by
  cases w with
  | nil => simp [step]
  | cons a u =>
    constructor
    · intro h
      simp only [step] at h
      split at h
      next hlen =>
        refine ⟨a, u.take (T.deletion - 1), u.drop (T.deletion - 1), by simp, ?_, ?_⟩
        · rw [List.length_take, Nat.min_eq_left (by omega)]
          have := T.deletion_pos
          omega
        · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt T.deletion_pos)
          rw [hq] at h ⊢
          simpa using (Option.some.inj h).symm
      next => contradiction
    · rintro ⟨b, middle, suffix, heq, hlen, rfl⟩
      cases heq
      simp [step, ← hlen]

/-- A tag system is stopped precisely on tapes shorter than its deletion number. -/
theorem step_eq_none_iff (w : List Γ) : T.step w = none ↔ w.length < T.deletion := by
  cases w with
  | nil => simpa [step] using T.deletion_pos
  | cons a u => simp [step]

/-- The deletion-two rule reads `a`, not `b` or the first symbol left in `u`. -/
@[simp] theorem step_of_deletion_eq_two (h : T.deletion = 2) (a b : Γ) (u : List Γ) :
    T.step (a :: b :: u) = some (u ++ T.appendant a) := by
  simp [step, h]

/-- Length of the appendant selected by the front symbol; an empty tape selects nothing. Only
selections made in successful steps count towards a run. -/
def selectedLength : List Γ → ℕ
  | a :: _ => (T.appendant a).length
  | [] => 0

/-- Each successful step deletes `T.deletion` symbols of the original tape and adds exactly the
selected appendant's length. The balance is stated without truncated subtraction. -/
theorem length_of_step {w v : List Γ} (h : T.step w = some v) :
    v.length + T.deletion = w.length + T.selectedLength w := by
  obtain ⟨a, u, s, rfl, hlen, rfl⟩ := (T.step_eq_some_iff).mp h
  simp [selectedLength, ← hlen]
  omega

/-- Over a successful run of `n` steps, final length plus `n` deletions equals initial length
plus the lengths selected at the preceding configurations. -/
theorem length_of_run {n : ℕ} {w v : List Γ} (h : runSteps T.step n w = some v) :
    v.length + n * T.deletion = w.length +
      ∑ i ∈ Finset.range n, (runSteps T.step i w).elim 0 T.selectedLength :=
  length_of_runSteps T.step List.length T.selectedLength T.deletion T.length_of_step h

end TagSystem

/-! ### Cyclic tag systems -/

/-- A cyclic tag system: a nonempty list of binary appendants, given as its first appendant and
the list of remaining ones. Its configurations are a phase in `Fin (rest.length + 1)` and a
binary word. -/
structure CyclicTagSystem where
  /-- The appendant used at phase zero. -/
  first : List Bool
  /-- The appendants used at the later phases, in order. -/
  rest : List (List Bool)

namespace CyclicTagSystem

variable (C : CyclicTagSystem)

/-- One step of a cyclic tag system: consume one bit, append the appendant at the current phase
only on Y (`true`), and advance the phase cyclically on either bit. `none` means that the tape is
empty. -/
def step : Fin (C.rest.length + 1) × List Bool → Option (Fin (C.rest.length + 1) × List Bool)
  | (j, b :: u) => some (j + 1, if b then u ++ (C.first :: C.rest).get j else u)
  | (_, []) => none

variable (j : Fin (C.rest.length + 1))

/-- A Y appends the word at the current phase, then advances. -/
@[simp] theorem step_yes (u : List Bool) :
    C.step (j, true :: u) = some (j + 1, u ++ (C.first :: C.rest).get j) := rfl

/-- An N skips even a nonempty appendant, but still advances. -/
@[simp] theorem step_no (u : List Bool) : C.step (j, false :: u) = some (j + 1, u) := rfl

/-- A cyclic tag system stops exactly when its tape is empty, at any phase. -/
@[simp] theorem step_eq_none_iff (w : List Bool) : C.step (j, w) = none ↔ w = [] := by
  cases w <;> simp [step]

/-- After `n` successful steps, the phase is the initial phase plus `n` modulo the period. In
particular, starting at phase zero schedules appendant `n` modulo the period. -/
theorem phase_of_run {n : ℕ} {x y : Fin (C.rest.length + 1) × List Bool}
    (h : runSteps C.step n x = some y) : y.1.val = (x.1.val + n) % (C.rest.length + 1) := by
  induction n generalizing y with
  | zero =>
    change some x = some y at h
    obtain rfl := Option.some.inj h
    simp [Nat.mod_eq_of_lt x.1.isLt]
  | succ n ih =>
    rw [runSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨⟨i, w⟩, hi, hy⟩ := h
    cases w with
    | nil => contradiction
    | cons b u =>
      obtain rfl := (Option.some.inj hy).symm
      change (i + 1).val = _
      rw [Fin.val_add, ih hi, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

/-- Length of the appendant a step appends: the current appendant on Y, nothing on N or on an
empty tape. Only selections made in successful steps count towards a run. -/
def selectedLength : Fin (C.rest.length + 1) × List Bool → ℕ
  | (j, true :: _) => ((C.first :: C.rest).get j).length
  | _ => 0

/-- Each successful step deletes one bit and adds exactly the selected appendant's length. -/
theorem length_of_step {x y : Fin (C.rest.length + 1) × List Bool} (h : C.step x = some y) :
    y.2.length + 1 = x.2.length + C.selectedLength x := by
  rcases x with ⟨i, w⟩
  cases w with
  | nil => contradiction
  | cons b u =>
    cases b <;> obtain rfl := (Option.some.inj h).symm
    all_goals simp [selectedLength]
    omega

/-- Over a successful run of `n` steps, final length plus `n` equals initial length plus the
lengths selected at the preceding configurations. -/
theorem length_of_run {n : ℕ} {x y : Fin (C.rest.length + 1) × List Bool}
    (h : runSteps C.step n x = some y) :
    y.2.length + n = x.2.length +
      ∑ i ∈ Finset.range n, (runSteps C.step i x).elim 0 C.selectedLength := by
  have := length_of_runSteps C.step (fun x => x.2.length) C.selectedLength 1 C.length_of_step h
  rwa [Nat.mul_one] at this

end CyclicTagSystem

end Cslib
