/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Fourier–Motzkin elimination

For a finite system of rational linear inequalities, eliminating one coordinate keeps the rows
with zero coefficient and compares every lower bound with every upper bound for that coordinate.
The resulting inequalities describe exactly the coordinate projection. If only one kind of bound
is present, its tightest member can be used to extend the point; if neither is present, any
rational value works.

## References

* Mikhail Lavrov, *Lecture 20: Fourier–Motzkin Elimination*, Math 482: Linear Programming,
  University of Illinois at Urbana-Champaign, March 13, 2020, §2.1 (pp. 1–2).
  <https://misha.fish/archive/docs/482-spring-2020/lecture20.pdf>
-/

public section

namespace MathlibExt.Geometry.LinearProgramming

open Finset

/-- **Fourier–Motzkin elimination.** For a finite rational system $Ax \le b$ and a column $j$,
fix values $y$ on all coordinates other than $j$. Write $r_i$ for $b_i$ minus the contribution
of those coordinates in row $i$. The point $y$ extends to a rational solution exactly when every
zero-coefficient row has $0 \le r_i$ and every lower bound $r_i/A_{ij}$ from a negative coefficient
is at most every upper bound $r_k/A_{kj}$ from a positive coefficient. An absent kind of bound
imposes no pairwise conditions. Thus the reduced system is feasible exactly when the original is,
and its solutions are exactly the projections of the original solutions.

Source: Mikhail Lavrov, *Lecture 20: Fourier–Motzkin Elimination*, §2.1 (pp. 1–2). -/
theorem exists_coordinate_extension_iff_fourier_motzkin {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (j : Fin n)
    (y : {k : Fin n // k ≠ j} → ℚ) :
    let r (i : Fin m) := b i - ∑ k : {k : Fin n // k ≠ j}, A i k * y k
    (∃ x : Fin n → ℚ, (∀ k : {k : Fin n // k ≠ j}, x k = y k) ∧
      ∀ i, A.mulVec x i ≤ b i) ↔
      (∀ i, A i j = 0 → 0 ≤ r i) ∧
      ∀ i k, A i j < 0 → 0 < A k j → r i / A i j ≤ r k / A k j := by
  dsimp only
  let r (i : Fin m) := b i - ∑ k : {k : Fin n // k ≠ j}, A i k * y k
  change _ ↔ (∀ i, A i j = 0 → 0 ≤ r i) ∧
    ∀ i k, A i j < 0 → 0 < A k j → r i / A i j ≤ r k / A k j
  have row_iff (x : Fin n → ℚ) (hx : ∀ k : {k : Fin n // k ≠ j}, x k = y k) (i : Fin m) :
      A.mulVec x i ≤ b i ↔ A i j * x j ≤ r i := by
    have hsum : ∑ k ∈ (univ : Finset (Fin n)).erase j, A i k * x k =
        ∑ k : {k : Fin n // k ≠ j}, A i k * y k := by
      rw [sum_subtype (p := fun k => k ≠ j) _ (fun k => by simp) (fun k => A i k * x k)]
      exact sum_congr rfl fun k _ => by rw [hx k]
    rw [Matrix.mulVec, dotProduct, ← sum_erase_add _ _ (mem_univ j), hsum]
    change _ ↔ A i j * x j ≤ b i - _
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨x, hx, h⟩
    have hxrow i := (row_iff x hx i).mp (h i)
    refine ⟨fun i hi => ?_, fun i k hi hk => ?_⟩
    · simpa [hi] using hxrow i
    · calc
        r i / A i j ≤ x j := (div_le_iff_of_neg' hi).2 (hxrow i)
        _ ≤ r k / A k j := (le_div_iff₀ hk).2 (by simpa only [mul_comm] using hxrow k)
  · rintro ⟨hzero, hpair⟩
    have hb : ∃ t : ℚ, (∀ i, A i j < 0 → r i / A i j ≤ t) ∧
        ∀ k, 0 < A k j → t ≤ r k / A k j := by
      let lo := univ.filter fun i => A i j < 0
      let hi := univ.filter fun i => 0 < A i j
      let bound i := r i / A i j
      by_cases hlo : lo.Nonempty
      · obtain ⟨i, hi, hmax⟩ := exists_max_image lo bound hlo
        refine ⟨bound i, fun k hk => hmax k (mem_filter.mpr ⟨mem_univ _, hk⟩), fun k hk => ?_⟩
        exact hpair i k (mem_filter.mp hi).2 hk
      · have no_lower i (h : A i j < 0) : False := hlo ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
        by_cases hhi : hi.Nonempty
        · obtain ⟨i, _, hmin⟩ := exists_min_image hi bound hhi
          exact ⟨bound i, fun k hk => (no_lower k hk).elim,
            fun k hk => hmin k (mem_filter.mpr ⟨mem_univ _, hk⟩)⟩
        · exact ⟨0, fun k hk => (no_lower k hk).elim,
            fun k hk => (hhi ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩).elim⟩
    obtain ⟨t, hlo, hhi⟩ := hb
    let x (k : Fin n) := if h : k ≠ j then y ⟨k, h⟩ else t
    have hx (k : {k : Fin n // k ≠ j}) : x k = y k := by simp [x, k.property]
    have hxj : x j = t := by simp [x]
    refine ⟨x, hx, fun i => (row_iff x hx i).2 ?_⟩
    rw [hxj]
    rcases lt_trichotomy (A i j) 0 with hneg | hz | hpos
    · simpa only [mul_comm] using (div_le_iff_of_neg hneg).1 (hlo i hneg)
    · simpa [hz] using hzero i hz
    · simpa only [mul_comm] using (le_div_iff₀ hpos).1 (hhi i hpos)

end MathlibExt.Geometry.LinearProgramming
