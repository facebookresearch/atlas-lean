/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covering and right Euclidean division for the Hurwitz order

## References

* J. Voight, *Quaternion Algebras*, v1.0.5 (10 January 2024), (11.1.3), p. 160;
  §11.3.1 and Lemma 11.3.2, p. 163; Exercise 11.8, p. 171.
-/

namespace Quaternion

/-- **Hurwitz order.** In the rational Hamilton quaternion algebra, the Hurwitz order is the
lattice with basis $1,i,j,(1+i+j+k)/2$.

Source: J. Voight, *Quaternion Algebras*, (11.1.3). -/
@[expose] public def hurwitzOrder : Subring (Quaternion ℚ) where
  carrier := {q | ∃ a b c d : ℤ, q =
    ⟨a + (d : ℚ) / 2, b + (d : ℚ) / 2, c + (d : ℚ) / 2, (d : ℚ) / 2⟩}
  zero_mem' := ⟨0, 0, 0, 0, by ext <;> norm_num⟩
  one_mem' := ⟨1, 0, 0, 0, by ext <;> norm_num⟩
  neg_mem' := by
    rintro _ ⟨a, b, c, d, rfl⟩
    refine ⟨-a, -b, -c, -d, ?_⟩
    ext <;> simp <;> ring
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨e, f, g, h, rfl⟩
    refine ⟨a + e, b + f, c + g, d + h, ?_⟩
    ext <;> simp <;> ring
  mul_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨e, f, g, h, rfl⟩
    -- Collect the four integer coefficients in the basis 1, i, j, (1+i+j+k)/2.
    refine ⟨a * e - b * (f + g + h) + c * (f - g) - d * (g + h),
      a * f + b * (e - g) + c * (f + h) + d * (f - g),
      a * g - b * (g + h) + c * (e + f + h) + d * f,
      a * h + b * (2 * g + h) - c * (2 * f + h) + d * (e - f + g + h), ?_⟩
    ext <;> simp <;> ring

/-- **Coordinate cosets of the Hurwitz order.** A rational quaternion belongs to the Hurwitz
order if and only if its four coordinates are all integers or all in $\mathbb Z+1/2$.

Source: J. Voight, *Quaternion Algebras*, proof of Lemma 11.1.2, p. 160. -/
public theorem mem_hurwitzOrder_iff (q : Quaternion ℚ) : q ∈ hurwitzOrder ↔
    (∃ a b c d : ℤ, q = ⟨a, b, c, d⟩) ∨
    ∃ a b c d : ℤ, q = ⟨a + 1/2, b + 1/2, c + 1/2, d + 1/2⟩ := by
  constructor
  · rintro ⟨a, b, c, d, rfl⟩
    rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; exact ⟨a+k, b+k, c+k, k, by ext <;> push_cast <;> ring⟩
    · right; exact ⟨a+k, b+k, c+k, k, by ext <;> push_cast <;> ring⟩
  · rintro (⟨a, b, c, d, rfl⟩ | ⟨a, b, c, d, rfl⟩)
    · exact ⟨a-d, b-d, c-d, 2*d, by ext <;> push_cast <;> ring⟩
    · exact ⟨a-d, b-d, c-d, 2*d+1, by ext <;> push_cast <;> ring⟩

section Cover

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R]

-- Round to each coset. The squared errors for one coordinate sum to at most 1/4.
private lemma two_roundings (x : R) : ∃ a b : ℤ,
    (x - a) ^ 2 + (x - ((b : R) + 1/2)) ^ 2 ≤ 1/4 := by
  have h₀ := Int.floor_le x
  have h₁ := Int.lt_floor_add_one x
  by_cases h : x ≤ ⌊x⌋ + (1/2 : R)
  · refine ⟨⌊x⌋, ⌊x⌋, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h)]
  · refine ⟨⌊x⌋+1, ⌊x⌋, ?_⟩
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr (le_of_not_ge h))]

private abbrev extendRat (q : Quaternion ℚ) : Quaternion R := ⟨q.re, q.imI, q.imJ, q.imK⟩

private lemma cover (x : Quaternion R) :
    ∃ q ∈ hurwitzOrder, normSq (x - extendRat q) ≤ 1/2 := by
  obtain ⟨a, a', ha⟩ := two_roundings x.re
  obtain ⟨b, b', hb⟩ := two_roundings x.imI
  obtain ⟨c, c', hc⟩ := two_roundings x.imJ
  obtain ⟨d, d', hd⟩ := two_roundings x.imK
  let u : Quaternion ℚ := ⟨a, b, c, d⟩
  let v : Quaternion ℚ := ⟨a'+1/2, b'+1/2, c'+1/2, d'+1/2⟩
  have h : normSq (x - extendRat u) + normSq (x - extendRat v) ≤ 1 := by
    simp [normSq_def', extendRat, u, v]
    linarith
  by_cases hu : normSq (x - extendRat u) ≤ 1/2
  · exact ⟨u, (mem_hurwitzOrder_iff _).2 (.inl ⟨a,b,c,d,rfl⟩), hu⟩
  · exact ⟨v, (mem_hurwitzOrder_iff _).2 (.inr ⟨a',b',c',d',rfl⟩), by linarith⟩

end Cover

/-- **Hurwitz lattice covering.** For every point of real four-space, identified with a real
Hamilton quaternion, some point in the coordinate image of the Hurwitz order has squared
Euclidean distance at most $1/2$ from it.

Source: J. Voight, *Quaternion Algebras*,
Exercise 11.8, p. 171. -/
public theorem exists_hurwitz_normSq_sub_le_half (x : Quaternion ℝ) :
    ∃ q ∈ hurwitzOrder, normSq (x - ⟨q.re, q.imI, q.imJ, q.imK⟩) ≤ 1/2 := cover x

/-- **Right norm-Euclidean division in the Hurwitz order.** For Hurwitz quaternions $a,b$ with
$b\ne0$, there are Hurwitz quaternions $q,r$ such that $a=bq+r$ and $N(r)<N(b)$, where $N$
is the sum of the squares of the coordinates.

Source: J. Voight, *Quaternion Algebras*,
Lemma 11.3.2, p. 163. -/
public theorem exists_hurwitz_division {a b : Quaternion ℚ} (ha : a ∈ hurwitzOrder)
    (hb : b ∈ hurwitzOrder) (hb₀ : b ≠ 0) : ∃ q ∈ hurwitzOrder, ∃ r ∈ hurwitzOrder,
      a = b * q + r ∧ normSq r < normSq b := by
  obtain ⟨q, hq, hdist⟩ := cover (b⁻¹ * a)
  have heq : extendRat (R := ℚ) q = q := by ext <;> simp
  rw [heq] at hdist
  refine ⟨q, hq, a - b*q, hurwitzOrder.sub_mem ha (hurwitzOrder.mul_mem hb hq), by abel, ?_⟩
  rw [← show b * (b⁻¹ * a - q) = a - b*q by rw [mul_sub, mul_inv_cancel_left₀ hb₀], map_mul]
  have hpos : 0 < normSq b := lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.mpr hb₀))
  exact (mul_lt_mul_of_pos_left (by linarith : normSq (b⁻¹ * a - q) < 1) hpos).trans_eq (mul_one _)

end Quaternion
