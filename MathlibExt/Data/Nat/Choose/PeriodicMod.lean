/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic

/-!
# Periodicity of binomial coefficients modulo a natural number

The proof is adapted from the Formal-Math repository's formalization of Theorem 1.3 of Alexandre Laugier
and Manjil P. Saikia, *Periodic Sequences modulo m*, arXiv:1209.2371v3 (2015).
-/

namespace Nat

/-- The sequence of binomial coefficients `n.choose x` in `ZMod m` has period `m ^ x`. -/
public theorem periodic_choose_zmod (x m : ℕ) :
    Function.Periodic (fun n : ℕ => (n.choose x : ZMod m)) (m ^ x) := by
  induction x with
  | zero => simp
  | succ x ih =>
    let k := m ^ x
    let d : ZMod m := (k.choose x.succ : ZMod m)
    -- Pascal's identity makes the increment along a shift by k independent of n.
    have hstep : Function.Semiconj (fun n : ℕ => (n.choose x.succ : ZMod m))
        (fun n => n + k) (fun z => z + d) := by
      intro n
      change ((n + k).choose x.succ : ZMod m) = (n.choose x.succ : ZMod m) + d
      induction n with
      | zero => simp [d]
      | succ n hn =>
        simp only [Nat.succ_add, choose_succ_succ, Nat.cast_add]
        rw [show ((n + k).choose x : ZMod m) = (n.choose x : ZMod m) from ih n, hn, add_assoc]
    -- After m shifts the increment is m • d, which is zero in ZMod m.
    intro n
    simpa only [Nat.pow_succ', add_right_iterate_apply, nsmul_eq_mul, Nat.cast_id, ZMod.natCast_self,
      zero_mul, add_zero] using hstep.iterate_right m n

/-- For a nonzero modulus, the sequence of binomial coefficients has a nonzero period. -/
public theorem exists_periodic_choose_zmod (x m : ℕ) (hm : m ≠ 0) :
    ∃ k : ℕ, k ≠ 0 ∧ Function.Periodic (fun n : ℕ => (n.choose x : ZMod m)) k :=
  ⟨m ^ x, Nat.ne_of_gt (Nat.pow_pos (Nat.pos_of_ne_zero hm)), periodic_choose_zmod x m⟩

end Nat
