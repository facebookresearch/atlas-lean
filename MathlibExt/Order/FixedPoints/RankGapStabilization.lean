/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints

/-!
# A local rank bound on stabilization

An increasing seed and a pre-fixed upper bound confine a monotone orbit to
an order interval. If a natural rank strictly increases along strict
comparisons within the interval, the orbit is fixed by the difference of the
endpoint ranks. The attained point is least among pre-fixed points above the
seed, without requiring a finite carrier, a bottom element or a lattice.
-/

public section

namespace Order

variable {α : Type*} [PartialOrder α]

/-- Iteration from an increasing seed stabilizes by the available rank gap.
The rank need not respect comparisons outside the given interval. -/
theorem iterate_fixed_at_rank_gap (f : α → α) (mono : Monotone f) {seed upper : α}
    (grow : seed ≤ f seed) (initial : seed ≤ upper) (prefixed : f upper ≤ upper)
    (rank : α → ℕ)
    (strict : ∀ ⦃x y⦄, seed ≤ x → y ≤ upper → x < y → rank x < rank y) :
    f (f^[rank upper - rank seed] seed) = f^[rank upper - rank seed] seed := by
  let orbit (n : ℕ) := f^[n] seed
  let gap := rank upper - rank seed
  change f (orbit gap) = orbit gap
  have step (n : ℕ) : orbit (n + 1) = f (orbit n) :=
    Function.iterate_succ_apply' f n seed
  have adjacent (n : ℕ) : orbit n ≤ orbit (n + 1) := by
    induction n with
    | zero =>
      rw [step 0]
      exact grow
    | succ n ih =>
      calc
        orbit (n + 1) = f (orbit n) := step n
        _ ≤ f (orbit (n + 1)) := mono ih
        _ = orbit (n + 1 + 1) := (step (n + 1)).symm
  have increasing : Monotone orbit := monotone_nat_of_le_succ adjacent
  have below (n : ℕ) : orbit n ≤ upper := by
    induction n with
    | zero => exact initial
    | succ n ih => rw [step n]; exact (mono ih).trans prefixed
  have stays (i : ℕ) (fixed : f (orbit i) = orbit i) (j : ℕ) (hij : i ≤ j) :
      orbit j = orbit i := by
    have offset (k : ℕ) : orbit (i + k) = orbit i := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.add_succ, step, ih, fixed]
    have eq : i + (j - i) = j := by omega
    exact (congrArg orbit eq).symm.trans (offset (j - i))
  by_contra notFixed
  have advance (n : ℕ) (hn : n ≤ gap) : orbit n < orbit (n + 1) := by
    refine lt_of_le_of_ne (adjacent n) ?_
    intro eq
    have fixed := (step n).symm.trans eq.symm
    have const := stays n fixed gap hn
    exact notFixed ((congrArg f const).trans (fixed.trans const.symm))
  have rise (n : ℕ) (hn : n ≤ gap + 1) : rank seed + n ≤ rank (orbit n) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have h := ih (by omega)
      have more := strict (increasing (Nat.zero_le n)) (below (n + 1))
        (advance n (by omega))
      omega
  have tooHigh := rise (gap + 1) le_rfl
  have topRank : rank (orbit (gap + 1)) ≤ rank upper := by
    rcases eq_or_lt_of_le (below (gap + 1)) with eq | lt
    · rw [eq]
    · exact (strict (increasing (Nat.zero_le _)) le_rfl lt).le
  have impossible : rank seed + (gap + 1) ≤ rank upper := tooHigh.trans topRank
  dsimp only [gap] at impossible
  omega

/-- The stabilized iterate is least among all pre-fixed points above the seed,
including points outside the interval used to prove termination. -/
theorem iterate_isLeast_prefixed_at_rank_gap (f : α → α) (mono : Monotone f)
    {seed upper : α} (grow : seed ≤ f seed) (initial : seed ≤ upper) (prefixed : f upper ≤ upper)
    (rank : α → ℕ)
    (strict : ∀ ⦃x y⦄, seed ≤ x → y ≤ upper → x < y → rank x < rank y) :
    IsLeast {x | seed ≤ x ∧ f x ≤ x} (f^[rank upper - rank seed] seed) := by
  have increases (n : ℕ) : seed ≤ f^[n] seed := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact grow.trans (mono ih)
  have compare (x : α) (hx : seed ≤ x) (pre : f x ≤ x) (n : ℕ) : f^[n] seed ≤ x := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact (mono ih).trans pre
  exact ⟨⟨increases _, (iterate_fixed_at_rank_gap f mono grow initial prefixed rank strict).le⟩,
    fun _ h ↦ compare _ h.1 h.2 _⟩

end Order
