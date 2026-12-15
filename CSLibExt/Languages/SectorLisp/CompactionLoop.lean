/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Std

/-!
# Operational semantics of the compaction word loop

`MoveLoop` is the guarded `while (C < B) M[--A] = M[--B]` relation. Its final state is
unique and equals a counted execution of `max(B-C, 0)` iterations. The frame theorem
covers every destination/source ordering. Access bounds are stated independently.

This module establishes loop control, frames and explicit access bounds. Transport of
the original source snapshot in overlapping ranges is a further obligation, to be
connected to the existing backward tape-copy result. No tree-preservation claim is
made by the loop relation itself. Arithmetic here is mathematical integer arithmetic.

Original formalization by jcguu95, with an explicit totality/determinism characterization.
-/
@[expose] public section

namespace Cslib.SectorLisp.C

/-- Mathematical word memory; finite RAM bounds are separate obligations. -/
abbrev Memory := Int → Int

/-- Write one mathematical word, preserving every other address. -/
def store (m : Memory) (a v : Int) : Memory := fun x => if x = a then v else m x

/-- Memory and both predecrement pointers after a finite word-copy execution. -/
structure MoveResult where
  /-- Resulting word memory. -/
  memory : Memory
  /-- Destination pointer. -/
  a : Int
  /-- Source pointer. -/
  b : Int

/-- Perform exactly `n` repetitions of `M[--A] = M[--B]`. -/
def move : Nat → Memory → Int → Int → MoveResult
  | 0, m, a, b => ⟨m, a, b⟩
  | n + 1, m, a, b => move n (store m (a - 1) (m (b - 1))) (a - 1) (b - 1)

/-- Each pointer decreases by exactly the number of iterations. -/
theorem move_frontiers (n : Nat) (m : Memory) (a b : Int) :
    (move n m a b).a = a - n ∧ (move n m a b).b = b - n := by
  induction n generalizing m a b with
  | zero => simp [move]
  | succ n ih =>
    have h := ih (store m (a - 1) (m (b - 1))) (a - 1) (b - 1)
    simp only [move]
    constructor <;> omega

/-- Words outside the exact destination interval are unchanged. -/
theorem move_frame (n : Nat) (m : Memory) (a b x : Int)
    (outside : ¬ (a - n ≤ x ∧ x < a)) :
    (move n m a b).memory x = m x := by
  induction n generalizing m a b x with
  | zero => rfl
  | succ n ih =>
    have ne : x ≠ a - 1 := by omega
    have outside' : ¬ ((a - 1) - n ≤ x ∧ x < a - 1) := by omega
    rw [move, ih _ _ _ _ outside']
    simp [store, ne]

/-- Operational while-loop relation, with the original `C < B` guard. -/
inductive MoveLoop (c : Int) : Memory → Int → Int → MoveResult → Prop where
  | done (m : Memory) (a b : Int) : b ≤ c → MoveLoop c m a b ⟨m, a, b⟩
  | step {m : Memory} {a b : Int} {r : MoveResult} : c < b →
      MoveLoop c (store m (a - 1) (m (b - 1))) (a - 1) (b - 1) r →
      MoveLoop c m a b r

/-- A finite counted execution satisfies the original strict source-pointer guard. -/
theorem move_loop (n : Nat) (m : Memory) (a b : Int) :
    MoveLoop (b - n) m a b (move n m a b) := by
  induction n generalizing m a b with
  | zero => exact .done m a b (by omega)
  | succ n ih =>
    apply MoveLoop.step (by omega)
    have hc : b - (n + 1 : Nat) = (b - 1) - n := by omega
    simpa only [move, hc] using ih (store m (a - 1) (m (b - 1))) (a - 1) (b - 1)

/-- Every execution of the guarded predecrement loop has a unique final state. -/
theorem moveLoop_unique {c : Int} {m : Memory} {a b : Int} {r s : MoveResult}
    (run : MoveLoop c m a b r) (other : MoveLoop c m a b s) : r = s := by
  induction run generalizing s with
  | done m a b stopped =>
    cases other with
    | done => rfl
    | step running _ => omega
  | step running _ ih =>
    cases other with
    | done => omega
    | step _ tail => exact ih tail

/-- The mathematical loop terminates for every initial memory and pair of pointers.
It executes `max(B-C, 0)` iterations; finite-machine arithmetic is a separate obligation. -/
theorem moveLoop_terminates (c : Int) (m : Memory) (a b : Int) :
    MoveLoop c m a b (move (b - c).toNat m a b) := by
  by_cases stopped : b ≤ c
  · have zero : (b - c).toNat = 0 := by omega
    simpa only [zero, move] using MoveLoop.done m a b stopped
  · have count : ((b - c).toNat : Int) = b - c :=
      Int.toNat_of_nonneg (by omega)
    have frontier_eq : b - ((b - c).toNat : Int) = c := by omega
    simpa only [frontier_eq] using move_loop (b - c).toNat m a b

/-- Exact operational characterization: the guard fixes the iteration count and final state. -/
theorem moveLoop_iff (c : Int) (m : Memory) (a b : Int) (r : MoveResult) :
    MoveLoop c m a b r ↔ r = move (b - c).toNat m a b := by
  constructor
  · intro run
    exact moveLoop_unique run (moveLoop_terminates c m a b)
  · intro result
    rw [result]
    exact moveLoop_terminates c m a b

/-- Sufficient finite-memory bounds for every load/store in the loop.
Sector Lisp C's M-relative RAM range is [-16384, 16384). -/
theorem move_access_bounds (n : Nat) (a b low high : Int)
    (order : b ≤ a) (lower : low ≤ b - n) (upper : a ≤ high)
    (i : Nat) (hi : i < n) :
    (low ≤ b - (i + 1 : Nat) ∧ b - (i + 1 : Nat) < high) ∧
    (low ≤ a - (i + 1 : Nat) ∧ a - (i + 1 : Nat) < high) := by
  constructor <;> constructor <;> omega

end Cslib.SectorLisp.C
