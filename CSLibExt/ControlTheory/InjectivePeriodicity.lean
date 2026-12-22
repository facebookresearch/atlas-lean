/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Periodicity from time zero under injective updates

Equal inputs at corresponding times and injective updates let us cancel equal successor
states back through a periodic run. For a finite state space, a collision among samples
at input-period boundaries therefore gives a period from time zero. Each initial state
has a period of at most the input period times the state count; the factorial of the
state count gives a common multiplier for all initial states.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- For a shift that preserves the input stream, equality of shifted and unshifted states
at any time is equivalent to equality at time zero, provided each update is injective. -/
theorem trajectory_period_eq_iff_return (S : Cslib.FLTS X U) (x : X) (input : ℕ → U)
    (hinj : ∀ u, Function.Injective (fun y => S.tr y u)) {q : ℕ}
    (hq : ∀ n, input (n + q) = input n) (n : ℕ) :
    trajectory S x input (n + q) = trajectory S x input n ↔ trajectory S x input q = x := by
  induction n with
  | zero => rw [Nat.zero_add, trajectory_zero]
  | succ n ih =>
    rw [Nat.succ_add, trajectory_succ, trajectory_succ, hq]
    exact ⟨fun h => ih.mp (hinj (input n) h),
      fun h => congrArg (fun y => S.tr y (input n)) (ih.mpr h)⟩

private theorem repeat_add_mul {A : Type*} (f : ℕ → A) {p : ℕ}
    (hp : ∀ n, f (n + p) = f n) (n k : ℕ) : f (n + p * k) = f n := by
  induction k with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hp, ih]

/-- With `m` states, injective updates, and input period `p > 0`, every initial state has
a positive period `p * d` from time zero with `d ≤ m`. The period need not be least. -/
theorem trajectory_periodic_of_injective [Fintype X] (S : Cslib.FLTS X U)
    (x : X) (input : ℕ → U) (hinj : ∀ u, Function.Injective (fun y => S.tr y u))
    (p : ℕ) (hp : 0 < p) (hperiod : ∀ n, input (n + p) = input n) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card X ∧ 0 < p * d ∧
      ∀ n, trajectory S x input (n + p * d) = trajectory S x input n := by
  let m := Fintype.card X
  let sample (i : Fin (m + 1)) := trajectory S x input (p * i.val)
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt sample (by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self m)
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  obtain ⟨i, j, hij, hj, he'⟩ : ∃ i j : ℕ, i < j ∧ j ≤ m ∧
      trajectory S x input (p * j) = trajectory S x input (p * i) := by
    rcases lt_or_gt_of_ne hab' with hlt | hgt
    · exact ⟨a.val, b.val, hlt, Nat.lt_succ_iff.mp b.isLt, he.symm⟩
    · exact ⟨b.val, a.val, hgt, Nat.lt_succ_iff.mp a.isLt, he⟩
  let d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have inputs (n : ℕ) : input (n + p * d) = input n := repeat_add_mul input hperiod n d
  have collision : trajectory S x input (p * i + p * d) = trajectory S x input (p * i) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hij.le]
    exact he'
  have ret := (trajectory_period_eq_iff_return S x input hinj inputs (p * i)).mp collision
  exact ⟨d, hd, (Nat.sub_le j i).trans hj, Nat.mul_pos hp hd,
    fun n => (trajectory_period_eq_iff_return S x input hinj inputs n).mpr ret⟩

/-- The input period times the factorial of the state count is a common positive period
for all starts, without choosing an individual cycle length in the statement. -/
theorem trajectory_common_period_factorial [Fintype X] (S : Cslib.FLTS X U)
    (x : X) (input : ℕ → U) (hinj : ∀ u, Function.Injective (fun y => S.tr y u))
    (p : ℕ) (hp : 0 < p) (hperiod : ∀ n, input (n + p) = input n) (n : ℕ) :
    trajectory S x input (n + p * (Fintype.card X).factorial) = trajectory S x input n := by
  obtain ⟨d, hd, hdm, _, hdperiod⟩ := trajectory_periodic_of_injective S x input hinj p hp hperiod
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hd hdm
  rw [hk, ← Nat.mul_assoc]
  exact repeat_add_mul (trajectory S x input) hdperiod n k

end ControlTheory
