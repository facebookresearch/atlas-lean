/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-! # Integral differences around the cyclic sector index -/

public noncomputable section

open Function Finset
open scoped BigOperators

namespace CyclicTetrahedra

namespace CyclicSum
variable {n : ℕ} [NeZero n]

@[expose]
def diff (f : ZMod n → ℤ) (i : ZMod n) : ℤ :=
  f i - f (i - 1)

@[expose]
def partialSum (f : ZMod n → ℤ) (i : ZMod n) : ℤ :=
  ∑ k ∈ range (i.val + 1), f (k : ZMod n)

lemma range_sum (f : ZMod n → ℤ) : (∑ k ∈ range n, f (k : ZMod n)) = ∑ i, f i := by
  apply Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ZMod n))
  · intros; exact mem_univ _
  · intro a ha b hb h; have e := congrArg ZMod.val h
    simpa [ZMod.val_natCast_of_lt (mem_range.mp ha),
      ZMod.val_natCast_of_lt (mem_range.mp hb)] using e
  · intro i _; exact ⟨i.val, mem_range.mpr (ZMod.val_lt _), ZMod.natCast_zmod_val _⟩
  · intros; rfl

lemma shift (f : ZMod n → ℤ) (a : ZMod n) : (∑ i, f (i + a)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight a) f

lemma sum_diff (f : ZMod n → ℤ) : ∑ i, diff f i = 0 := by
  unfold diff
  rw [sum_sub_distrib,
    show (∑ i, f (i - 1)) = ∑ i, f i from by
      simpa only [sub_eq_add_neg] using shift f (-1)]
  exact sub_self _

/-- **Every zero-sum integral sequence on a finite cycle is a cyclic difference.**

For a sequence indexed by the residue classes modulo $n>0$, sum from index zero through
the chosen index, inclusive. If the total sum vanishes, the difference of successive
partial sums recovers the sequence, including the step across index zero.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 8, printed p. 131. -/
lemma diff_prefix (f : ZMod n → ℤ) (zero : ∑ i, f i = 0) : diff (partialSum f) = f := by
  have step (i : ZMod n) : partialSum f (i + 1) - partialSum f i = f (i + 1) := by
    have e : ((i.val + 1 : ℕ) : ZMod n) = i + 1 := by simp
    by_cases h : i.val + 1 < n
    · have v : (i + 1).val = i.val + 1 := by rw [← e, ZMod.val_natCast_of_lt h]
      rw [partialSum, partialSum, v, sum_range_succ, e]; ring
    · have last : i.val + 1 = n := by have hi := ZMod.val_lt i; omega
      have hi : i + 1 = 0 := by rw [← e, last]; simp
      rw [hi, partialSum, partialSum, last, ZMod.val_zero, zero_add, sum_range_one,
        range_sum, zero, sub_zero]
      simp
  funext i; have h := step (i - 1); simpa only [diff, sub_add_cancel] using h

lemma prefix_diff (f : ZMod n → ℤ) (i : ZMod n) :
    partialSum (diff f) i = f i - f (-1) := by
  have h (k : ℕ) :
    (∑ j ∈ range (k + 1), diff f (j : ZMod n)) = f (k : ZMod n) - f (-1) := by
    induction k with
    | zero => simp [diff]
    | succ k ih =>
      rw [sum_range_succ, ih, diff, Nat.cast_succ, add_sub_cancel_right]; ring
  simpa [partialSum] using h i.val

lemma constant_of_diff {f : ZMod n → ℤ} (h : ∀ i, diff f i = 0) (i : ZMod n) :
    f i = f 0 := by
  have hz : diff f = 0 := funext h
  have e := prefix_diff f i; have e0 := prefix_diff f 0
  simp [hz, partialSum] at e e0; lia

end CyclicSum
end CyclicTetrahedra
