/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Ring.Invertible
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Idempotent commutators in a ring in which two is invertible

For the additive commutator $[a,b]=ab-ba$, changing variables between idempotents and
involutions accounts for the factor four. The sum and the difference of the two ordered
products of involutions yield a criterion involving a commuting square root.
-/

namespace IdempotentCommutator

variable {R : Type*} [Ring R] [Invertible (2 : R)]

private abbrev quarter : R := (⅟ (2 : R)) ^ 2

private theorem fourU : IsUnit (4 : R) := by
  have h := isUnit_of_invertible (2 : R)
  simpa only [show (2 : R) * 2 = 4 by norm_num] using h.mul h

private lemma four_quarter : (4 : R) * quarter = 1 := by
  rw [show (4 : R) = 2 * 2 by norm_num, quarter, pow_two, mul_assoc, ← mul_assoc (2 : R) (⅟2),
    mul_invOf_self, one_mul, mul_invOf_self]

omit [Invertible (2 : R)] in
private lemma four_as_ones : (4 : R) = 1 + 1 + 1 + 1 := by norm_num

omit [Invertible (2 : R)] in
private lemma two_as_ones : (2 : R) = 1 + 1 := by norm_num

private def idemRep (t : R) :=
  ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧ p * q - q * p = t

private def invRep (t : R) := ∃ u v : R, u ^ 2 = 1 ∧ v ^ 2 = 1 ∧ u * v - v * u = 4 * t

private def rootRep (t : R) :=
  ∃ u s : R, u ^ 2 = 1 ∧ u * t = -(t * u) ∧ Commute u s ∧ Commute s t ∧ s ^ 2 = t ^ 2 + quarter

private lemma center (u : R) (hu : u ^ 2 = 1) : ∃ p : R, IsIdempotentElem p ∧ 2 * p = u + 1 := by
  let p := ⅟(2 : R) * (u + 1)
  have e : 2 * p = u + 1 := by
    rw [show 2 * p = (2 * ⅟(2 : R)) * (u + 1) from (mul_assoc ..).symm, mul_invOf_self, one_mul]
  refine ⟨p, fourU.mul_right_inj.mp ?_, e⟩
  change 4 * (p * p) = 4 * p
  calc _ = (2 * p) * (2 * p) := by
         simp only [four_as_ones (R := R), two_as_ones (R := R)]; noncomm_ring
       _ = 2 * (u + 1) := by
         rw [e]
         simp only [two_as_ones (R := R)]
         noncomm_ring [show u * u = 1 from (pow_two u) ▸ hu]
       _ = _ := by rw [← e]; simp only [four_as_ones (R := R), two_as_ones (R := R)]; noncomm_ring

private theorem idem_iff (t : R) : idemRep t ↔ invRep t := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    refine ⟨2 * p - 1, 2 * q - 1, ?_, ?_, ?_⟩
    · simp only [two_as_ones (R := R)]; noncomm_ring [hp.eq]
    · simp only [two_as_ones (R := R)]; noncomm_ring [hq.eq]
    · simp only [four_as_ones (R := R), two_as_ones (R := R)]; noncomm_ring
  · rintro ⟨u, v, hu, hv, he⟩
    obtain ⟨p, hp, ep⟩ := center u hu
    obtain ⟨q, hq, eq⟩ := center v hv
    refine ⟨p, q, hp, hq, fourU.mul_right_inj.mp ?_⟩
    calc _ = (2 * p) * (2 * q) - (2 * q) * (2 * p) := by
           simp only [four_as_ones (R := R), two_as_ones (R := R)]; noncomm_ring
         _ = _ := by rw [ep, eq, ← he]; noncomm_ring

private theorem inv_iff (t : R) : invRep t ↔ rootRep t := by
  constructor
  · rintro ⟨u, v, hu, hv, he⟩
    rw [pow_two] at hu hv
    -- The two products are inverse to each other; conjugating by u exchanges them.
    let x := u * v
    let y := v * u
    let s := quarter * (x + y)
    have ht : 4 * t = x - y := he.symm
    have hs : 4 * s = x + y := by
      change 4 * (quarter * (x + y)) = _; rw [← mul_assoc, four_quarter, one_mul]
    have xy : x * y = 1 := by
      change u * v * (v * u) = 1; rw [mul_assoc, ← mul_assoc v v, hv, one_mul, hu]
    have yx : y * x = 1 := by
      change v * u * (u * v) = 1; rw [mul_assoc, ← mul_assoc u u, hu, one_mul, hv]
    have ux : u * x = y * u := by
      change u * (u * v) = (v * u) * u; rw [← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
    have uy : u * y = x * u := (mul_assoc ..).symm
    refine ⟨u, s, pow_two u ▸ hu, fourU.mul_right_inj.mp ?_, fourU.mul_right_inj.mp ?_,
      fourU.mul_right_inj.mp (fourU.mul_right_inj.mp ?_),
      fourU.mul_right_inj.mp (fourU.mul_right_inj.mp ?_)⟩
    · calc _ = u * (4 * t) := by simp only [four_as_ones (R := R)]; noncomm_ring
           _ = -((4 * t) * u) := by rw [ht, mul_sub, sub_mul, ux, uy]; abel
           _ = _ := by simp only [four_as_ones (R := R)]; noncomm_ring
    · calc _ = u * (4 * s) := by simp only [four_as_ones (R := R)]; noncomm_ring
           _ = (4 * s) * u := by rw [hs, mul_add, add_mul, ux, uy, add_comm]
           _ = _ := by simp only [four_as_ones (R := R)]; noncomm_ring
    · calc _ = (4 * s) * (4 * t) := by simp only [four_as_ones (R := R)]; noncomm_ring
           _ = (4 * t) * (4 * s) := by rw [ht, hs]; noncomm_ring [xy, yx]
           _ = _ := by simp only [four_as_ones (R := R)]; noncomm_ring
    · calc _ = (4 * s) ^ 2 := by simp only [four_as_ones (R := R)]; noncomm_ring
           _ = (4 * t) ^ 2 + 4 := by
             rw [ht, hs]; simp only [four_as_ones (R := R)]; noncomm_ring [xy, yx]
           _ = _ := by
             rw [mul_add, mul_add, four_quarter, mul_one]
             simp only [four_as_ones (R := R)]
             noncomm_ring
  · rintro ⟨u, s, hu, anti, us, st, hs⟩
    -- Use the two descriptions of v in opposite factors in its square.
    let v := 2 * u * (s + t)
    have he : v = 2 * (s - t) * u := by
      change 2 * u * (s + t) = _
      rw [mul_assoc, mul_add, us.eq, anti]
      simp only [two_as_ones (R := R)]
      noncomm_ring
    have uv : u * v = 2 * (s + t) := by
      calc _ = 2 * u ^ 2 * (s + t) := by
             dsimp only [v]; simp only [two_as_ones (R := R)]; noncomm_ring
           _ = _ := by rw [hu, mul_one]
    have vu : v * u = 2 * (s - t) := by rw [he, mul_assoc, ← pow_two, hu, mul_one]
    refine ⟨u, v, hu, ?_, by
      rw [uv, vu]
      simp only [four_as_ones (R := R), two_as_ones (R := R)]
      noncomm_ring⟩
    calc v ^ 2 = (2 * (s - t)) * (u * v) := by rw [pow_two, ← mul_assoc (2 * (s - t)) u v, ← he]
         _ = 4 * (s ^ 2 - t ^ 2) := by
           rw [uv]; simp only [four_as_ones (R := R), two_as_ones (R := R)]; noncomm_ring [st.eq]
         _ = 1 := by rw [hs, add_sub_cancel_left, four_quarter]

/-- **Three characterizations of a commutator of two idempotents.**

In a unital ring in which $2$ is invertible, the following conditions on $t$ are equivalent:

1. $t=pq-qp$ for some idempotents $p,q$.
2. $4t=uv-vu$ for some involutions $u,v$.
3. There are $u,s$ such that $u^2=1$, $ut=-tu$, $s$ commutes with both $u$ and $t$, and
   $s^2=t^2+1/4$.

Here $1/4=(2^{-1})^2$. The ring need not be commutative, a division ring, or of characteristic
zero, and neither idempotent is prescribed.

Source: R. Drnovšek, *On commutators of idempotents*, Linear and Multilinear Algebra 73 (2025),
no. 4, 649–654, [DOI](https://doi.org/10.1080/03081087.2024.2368734), read in
[arXiv:2311.16724v1](https://arxiv.org/pdf/2311.16724v1#page=2), Theorem 2.1, pp. 2–3. -/
public theorem iff_involution_and_square_root (t : R) :
    let A := ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧ p * q - q * p = t
    let B := ∃ u v : R, u ^ 2 = 1 ∧ v ^ 2 = 1 ∧ u * v - v * u = 4 * t
    let C := ∃ u s : R, u ^ 2 = 1 ∧ u * t = -(t * u) ∧ Commute u s ∧ Commute s t ∧
      s ^ 2 = t ^ 2 + (⅟ (2 : R)) ^ 2
    (A ↔ B) ∧ (B ↔ C) := by
  exact ⟨idem_iff t, inv_iff t⟩

end IdempotentCommutator
