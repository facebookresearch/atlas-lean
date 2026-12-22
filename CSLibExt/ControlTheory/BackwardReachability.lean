/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Guarded backward reachability in discrete time

Work backward from a terminal set by taking predecessors that satisfy a state guard.
Membership after `n` iterations is equivalent to having an input word of exactly `n`
steps that ends in the terminal set and satisfies the guard at every strictly earlier time.
The terminal state need not satisfy the guard.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- States that satisfy the guard now and admit an update into the target set. -/
def guardedPredecessor (S : Cslib.FLTS X U) (guard target : Set X) : Set X :=
  {x | x ∈ guard ∧ ∃ u : U, S.tr x u ∈ target}

/-- Take `n` guarded predecessors of a terminal set. At zero steps only the target matters. -/
def guardedBackward (S : Cslib.FLTS X U) (guard target : Set X) : ℕ → Set X
  | 0 => target
  | n + 1 => guardedPredecessor S guard (guardedBackward S guard target n)

/-- A longer backward computation can be split at an intermediate horizon. -/
theorem guardedBackward_add (S : Cslib.FLTS X U) (guard target : Set X) (m n : ℕ) :
    guardedBackward S guard target (m + n) =
      guardedBackward S guard (guardedBackward S guard target n) m := by
  induction m with
  | zero => simp only [Nat.zero_add, guardedBackward]
  | succ m ih =>
    rw [Nat.succ_add]
    change guardedPredecessor S guard (guardedBackward S guard target (m + n)) =
      guardedPredecessor S guard (guardedBackward S guard (guardedBackward S guard target n) m)
    rw [ih]

/-- Enlarging either the guard or the target preserves guarded backward reachability. -/
theorem guardedBackward_mono (S : Cslib.FLTS X U) {g g' t t' : Set X}
    (hg : g ⊆ g') (ht : t ⊆ t') (n : ℕ) :
    guardedBackward S g t n ⊆ guardedBackward S g' t' n := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rintro x ⟨hx, u, hu⟩
    exact ⟨hg hx, u, ih hu⟩

/-- The predecessor construction gives exactly the states with a guarded input word of
length `n`. The `k`th prefix checks the state before input `k`, not the terminal state. -/
theorem mem_guardedBackward_iff (S : Cslib.FLTS X U) (guard target : Set X) (x : X) (n : ℕ) :
    x ∈ guardedBackward S guard target n ↔
      ∃ word : List U, word.length = n ∧ word.foldl S.tr x ∈ target ∧
        ∀ k < n, (word.take k).foldl S.tr x ∈ guard := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro hx
      exact ⟨[], rfl, hx, fun k hk => (Nat.not_lt_zero k hk).elim⟩
    · rintro ⟨word, hlen, hend, _⟩
      obtain rfl := List.length_eq_zero_iff.mp hlen
      exact hend
  | succ n ih =>
    constructor
    · rintro ⟨hx, u, hu⟩
      obtain ⟨word, hlen, hend, hpast⟩ := (ih (S.tr x u)).mp hu
      refine ⟨u :: word, congrArg Nat.succ hlen, hend, ?_⟩
      intro k hk
      cases k with
      | zero => exact hx
      | succ k => exact hpast k (Nat.lt_of_succ_lt_succ hk)
    · rintro ⟨word, hlen, hend, hpast⟩
      cases word with
      | nil => simp at hlen
      | cons u word =>
        refine ⟨hpast 0 (Nat.zero_lt_succ n), u, (ih (S.tr x u)).mpr ?_⟩
        have hlen' : word.length = n := Nat.succ.inj hlen
        exact ⟨word, hlen', hend, fun k hk => hpast (k + 1) (Nat.succ_lt_succ hk)⟩

end ControlTheory
