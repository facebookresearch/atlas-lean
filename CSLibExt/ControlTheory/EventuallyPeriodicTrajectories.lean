/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Eventual periodicity of finite-state trajectories

Under a periodic input, a repeated state at two input-period boundaries yields identical
future states at corresponding offsets. If the state type has `m` elements, a collision
occurs among the first `m + 1` boundaries. The eventual state period may be a multiple of
the input period, and the trajectory need not be periodic from its initial state.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- Two positions in a trajectory with equal states and equal future inputs have equal
states at every corresponding future offset. -/
theorem trajectory_add_eq_of_state_and_input_agree (S : Cslib.FLTS X U)
    (x : X) (input : ℕ → U) {a b : ℕ}
    (hstate : trajectory S x input a = trajectory S x input b)
    (hinput : ∀ n, input (a + n) = input (b + n)) (n : ℕ) :
    trajectory S x input (a + n) = trajectory S x input (b + n) := by
  induction n with
  | zero => simpa only [Nat.add_zero] using hstate
  | succ n ih => simp only [Nat.add_succ, trajectory_succ, ih, hinput]

private theorem input_add_multiple_eq (input : ℕ → U) {p : ℕ}
    (hp : ∀ n, input (n + p) = input n) (n k : ℕ) : input (n + p * k) = input n := by
  induction k with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hp, ih]

/-- If `p > 0` is an input period, the trajectory has a transient of length `p * i`
with `i < Fintype.card X`, followed by a period `p * d` with `0 < d ≤ Fintype.card X`.
The period need not be least. -/
theorem trajectory_eventually_periodic_of_periodic_input [Fintype X]
    (S : Cslib.FLTS X U) (x : X) (input : ℕ → U) (p : ℕ) (hp : 0 < p)
    (hperiod : ∀ n, input (n + p) = input n) :
    ∃ i d : ℕ, i < Fintype.card X ∧ 0 < d ∧ d ≤ Fintype.card X ∧
      0 < p * d ∧ ∀ n, trajectory S x input (p * i + n + p * d) =
        trajectory S x input (p * i + n) := by
  let m := Fintype.card X
  let sample (i : Fin (m + 1)) := trajectory S x input (p * i.val)
  obtain ⟨a, b, hab, hsample⟩ := Fintype.exists_ne_map_eq_of_card_lt sample (by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self m)
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hcollision : ∃ i j : ℕ, i < j ∧ j ≤ m ∧
      trajectory S x input (p * i) = trajectory S x input (p * j) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a.val, b.val, hlt, Nat.lt_succ_iff.mp b.isLt, hsample⟩
    · exact ⟨b.val, a.val, hgt, Nat.lt_succ_iff.mp a.isLt, hsample.symm⟩
  obtain ⟨i, j, hij, hj, hjstate⟩ := hcollision
  let d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  refine ⟨i, d, Nat.lt_of_lt_of_le hij hj, hd,
    (Nat.sub_le j i).trans hj, Nat.mul_pos hp hd, ?_⟩
  have hstates := trajectory_add_eq_of_state_and_input_agree S x input hjstate (fun n => by
    rw [Nat.add_comm (p * i) n, Nat.add_comm (p * j) n,
      input_add_multiple_eq input hperiod, input_add_multiple_eq input hperiod])
  intro n
  have htime : p * j + n = p * i + n + p * d := by
    rw [Nat.add_right_comm (p * i) n (p * d), ← Nat.mul_add, Nat.add_sub_of_le hij.le]
  rw [← htime]
  exact (hstates n).symm

end ControlTheory
