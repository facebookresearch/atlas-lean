/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# First visits within a finite horizon

A Boolean state test can be checked as the run advances, starting at time zero and including
the last allowed state. Return its first success, or report that the entire prefix failed.
The state at time `n` depends on inputs at times strictly less than `n`.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- Search for the first successful state among times `0` through `n`, inclusive. At each
unsuccessful nonterminal state the search consumes one input and advances the state once. -/
def firstHitWithin (S : Cslib.FLTS X U) (test : X → Bool) : ℕ → X → (ℕ → U) → Option ℕ
  | 0, x, _ => if test x then some 0 else none
  | n + 1, x, input =>
      if test x then some 0
      else (firstHitWithin S test n (S.tr x (input 0)) (fun j => input (j + 1))).map Nat.succ

private theorem trajectory_after_one (S : Cslib.FLTS X U) (x : X) (input : ℕ → U) (n : ℕ) :
    trajectory S (S.tr x (input 0)) (fun j => input (j + 1)) n =
      trajectory S x input (n + 1) := by
  induction n with
  | zero => rw [trajectory_zero, trajectory_succ, trajectory_zero]
  | succ n ih =>
    rw [trajectory_succ S (S.tr x (input 0)) _ n, trajectory_succ S x input (n + 1), ih]

/-- A returned index is within the horizon, satisfies the test, and has no earlier hit. -/
theorem firstHitWithin_eq_some_iff (S : Cslib.FLTS X U) (test : X → Bool)
    (n : ℕ) (x : X) (input : ℕ → U) (k : ℕ) :
    firstHitWithin S test n x input = some k ↔
      k ≤ n ∧ test (trajectory S x input k) = true ∧
        ∀ j < k, test (trajectory S x input j) = false := by
  induction n generalizing x input k with
  | zero =>
    cases k <;> cases h : test x <;> simp [firstHitWithin, h]
  | succ n ih =>
    cases h : test x with
    | true =>
      cases k with
      | zero => simp [firstHitWithin, h]
      | succ k =>
        constructor
        · simp [firstHitWithin, h]
        · rintro ⟨_, _, before⟩
          have hbad := before 0 (Nat.zero_lt_succ k)
          simp [h] at hbad
    | false =>
      cases k with
      | zero =>
        cases hnext : firstHitWithin S test n (S.tr x (input 0)) (fun j => input (j + 1)) <;>
          simp [firstHitWithin, h, hnext]
      | succ k =>
        let next := firstHitWithin S test n (S.tr x (input 0)) (fun j => input (j + 1))
        have hmap : next.map Nat.succ = some (k + 1) ↔ next = some k := by
          cases next <;> simp
        have step : firstHitWithin S test (n + 1) x input = next.map Nat.succ := by
          simp [firstHitWithin, h, next]
        rw [step, hmap]
        change firstHitWithin S test n (S.tr x (input 0)) (fun j => input (j + 1)) = some k ↔ _
        rw [ih]
        constructor
        · rintro ⟨hle, hit, before⟩
          refine ⟨Nat.succ_le_succ hle, ?_, ?_⟩
          · simpa only [trajectory_after_one] using hit
          · intro j hj
            cases j with
            | zero => simpa only [trajectory_zero] using h
            | succ j =>
              simpa only [trajectory_after_one] using before j (Nat.lt_of_succ_lt_succ hj)
        · rintro ⟨hle, hit, before⟩
          refine ⟨Nat.le_of_succ_le_succ hle, ?_, ?_⟩
          · simpa only [trajectory_after_one] using hit
          · intro j hj
            rw [trajectory_after_one]
            exact before (j + 1) (Nat.succ_lt_succ hj)

/-- Failure is exact: the test is false at every state through the inclusive horizon. -/
theorem firstHitWithin_eq_none_iff (S : Cslib.FLTS X U) (test : X → Bool)
    (n : ℕ) (x : X) (input : ℕ → U) :
    firstHitWithin S test n x input = none ↔
      ∀ k ≤ n, test (trajectory S x input k) = false := by
  induction n generalizing x input with
  | zero => cases h : test x <;> simp [firstHitWithin, h]
  | succ n ih =>
    cases h : test x with
    | true =>
      constructor
      · simp [firstHitWithin, h]
      · intro all
        have hbad := all 0 (Nat.zero_le _)
        simp [h] at hbad
    | false =>
      let next := firstHitWithin S test n (S.tr x (input 0)) (fun j => input (j + 1))
      have hmap : next.map Nat.succ = none ↔ next = none := by cases next <;> simp
      have step : firstHitWithin S test (n + 1) x input = next.map Nat.succ := by
        simp [firstHitWithin, h, next]
      rw [step, hmap]
      change firstHitWithin S test n (S.tr x (input 0)) (fun j => input (j + 1)) = none ↔ _
      rw [ih]
      constructor
      · intro all k hk
        cases k with
        | zero => simpa only [trajectory_zero] using h
        | succ k =>
          simpa only [trajectory_after_one] using all k (Nat.le_of_succ_le_succ hk)
      · intro all k hk
        rw [trajectory_after_one]
        exact all (k + 1) (Nat.succ_le_succ hk)

/-- Only the first `n` inputs can affect the search through state `n`. -/
theorem firstHitWithin_eq_of_agreeBefore (S : Cslib.FLTS X U) (test : X → Bool)
    (n : ℕ) (x : X) (input other : ℕ → U) (agree : ∀ j < n, input j = other j) :
    firstHitWithin S test n x input = firstHitWithin S test n x other := by
  induction n generalizing x input other with
  | zero => rfl
  | succ n ih =>
    have h0 := agree 0 (Nat.zero_lt_succ n)
    have hshift := ih (S.tr x (input 0)) (fun j => input (j + 1)) (fun j => other (j + 1))
      (fun j hj => agree (j + 1) (Nat.succ_lt_succ hj))
    simp only [firstHitWithin, ← h0, hshift]

end ControlTheory
