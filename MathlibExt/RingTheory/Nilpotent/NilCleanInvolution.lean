/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.Ring.Defs

import Mathlib.Algebra.Ring.Idempotent
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Nil-clean involutions

This result is Proposition 1 of Janez Šter's paper *Nil clean involutions*
(arXiv:1512.02277v2). The proof adapts this repository's formalization of Šter's paper
in `FormalizedPapers/Algebra/Ster2015/NilCleanInvolutions/Main.lean`.
-/

/-- If an involution is a sum of an idempotent and a nilpotent, its idempotent summand is
`1` and the involution minus `1` is nilpotent. The ring may be noncommutative. -/
public theorem eq_one_and_isNilpotent_sub_one_of_sq_eq_one_of_eq_add
    {R : Type*} [Ring R] {a e q : R} (ha : a ^ 2 = 1)
    (he : IsIdempotentElem e) (hq : IsNilpotent q) (haeq : a = e + q) :
    e = 1 ∧ IsNilpotent (a - 1) := by
  let r := q * (1 + q)
  have hr : r = 1 + a - a * e - e * a := by
    have hq' : q = a - e := by rw [haeq, add_sub_cancel_left]
    calc
      r = a * a + a - a * e - e * a + (e * e - e) := by
        dsimp only [r]
        rw [hq']
        noncomm_ring
      _ = _ := by rw [← pow_two, ha, he.eq, sub_self, add_zero]
  have her : Commute e r := by
    rw [hr]
    change e * (1 + a - a * e - e * a) = (1 + a - a * e - e * a) * e
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, ← mul_assoc, he.eq]
    rw [mul_assoc a e e, he.eq]
    abel
  have hfr : Commute (1 - e) r := (Commute.one_left r).sub_left her
  have hfa : (1 - e) * a = (1 - e) * q := by
    rw [haeq, mul_add, he.one_sub_mul_self, zero_add]
  -- The complement semiconjugates a unit to the nilpotent element r.
  have h : SemiconjBy (1 - e) (a * (1 + q)) r := by
    calc
      (1 - e) * (a * (1 + q)) = (1 - e) * r := by
        rw [← mul_assoc, hfa, mul_assoc]
      _ = r * (1 - e) := hfr.eq
  have hau : IsUnit a := isUnit_mul_self_iff.mp <| by
    rw [← pow_two, ha]
    exact isUnit_one
  have hu : IsUnit (a * (1 + q)) := hau.mul hq.isUnit_one_add
  have hqr : Commute q (1 + q) := (Commute.one_right q).add_right (Commute.refl q)
  obtain ⟨n, hn⟩ : IsNilpotent r := hqr.isNilpotent_mul_right hq
  have hf : 1 - e = 0 := (hu.pow n).mul_right_cancel <| by
    simpa only [hn, zero_mul] using (h.pow_right n).eq
  have he' : e = 1 := (sub_eq_zero.mp hf).symm
  exact ⟨he', by simpa only [haeq, he', add_sub_cancel_left] using hq⟩
