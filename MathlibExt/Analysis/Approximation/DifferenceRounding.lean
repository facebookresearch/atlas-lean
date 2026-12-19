/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Directional margins in rounding pairwise differences

A margin at `i` reduces the allowed error on every difference starting at `i`. For
sufficiency, choose an anchor minimizing a weighted sum of fractional parts. Moving the
anchor to any other coordinate gives the corresponding bound. For necessity, place the
coordinates in a cycle whose successive increments are strictly below the margins and
have sum one. Integer labels would have to be nonincreasing all the way around the cycle,
even after accounting for the extra turn.
-/

public section

namespace MathlibExt.Analysis.Approximation

open Finset

variable {I : Type*} [Fintype I]

/-- For nonnegative margins `w` on a nonempty finite type with total at most one, every
real family `x` has an anchor `a` such that the fractional part of `x i - x a` is at most
`1 - w i` simultaneously for all `i`. -/
theorem exists_weighted_rounding [Nonempty I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i ≤ 1) (x : I → ℝ) :
    ∃ a, ∀ i, Int.fract (x i - x a) ≤ 1 - w i := by
  classical
  let r (a i : I) := Int.fract (x i - x a)
  let cost (a : I) := ∑ i, w i * r a i
  obtain ⟨a, _, ha⟩ := exists_min_image univ cost univ_nonempty
  refine ⟨a, fun j => ?_⟩
  let δ := 1 - r a j
  have hd : 0 ≤ δ := sub_nonneg.mpr (Int.fract_lt_one _).le
  have move (i : I) : r j i ≤ r a i + δ := by
    have hfloor : (-1 : ℤ) ≤ ⌊r a i - r a j⌋ := by
      rw [Int.le_floor]
      push_cast
      have hi : 0 ≤ r a i := Int.fract_nonneg _
      have hj : r a j < 1 := Int.fract_lt_one _
      linarith
    have heq : r j i = Int.fract (r a i - r a j) := by
      unfold r
      rw [Int.fract_fract_sub_fract, sub_sub_sub_cancel_right]
    have hl : (-1 : ℝ) ≤ (⌊r a i - r a j⌋ : ℝ) := by exact_mod_cast hfloor
    rw [heq, Int.fract]
    unfold δ
    linarith
  have charge (i : I) : w i * r j i + (if i = j then w i else 0) ≤
      w i * r a i + w i * δ := by
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left rfl, show r j j = 0 by simp [r]]
      unfold δ
      linarith
    · rw [ite_eq_right hij, add_zero, ← mul_add]
      exact mul_le_mul_of_nonneg_left (move i) (hw i)
  have hsum : cost j + w j ≤ cost a + (∑ i, w i) * δ := by
    simpa only [cost, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_mul] using
      (sum_le_sum (s := univ) fun i _ => charge i)
  have inc : (∑ i, w i) * δ ≤ δ := mul_le_of_le_one_left hd hs
  have hmin := ha j (mem_univ j)
  change r a j ≤ 1 - w j
  linarith [show δ = 1 - r a j from rfl]

/-- Given nonnegative margins `w` on a finite type, every real family `x` admits integer
labels `z` such that the signed error `(x i - x j) - (z i - z j)` is at most `1 - w i`
for all ordered pairs (including equal indices) if and only if the margins sum to at most
one. The integer labels need not be chosen by a prescribed rounding rule. -/
theorem difference_rounding_iff (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∀ x : I → ℝ, ∃ z : I → ℤ, ∀ i j, (x i - x j) - ((z i : ℝ) - z j) ≤ 1 - w i) ↔
    ∑ i, w i ≤ 1 := by
  rcases isEmpty_or_nonempty I with he | hn
  · exact iff_of_true (fun _ => ⟨fun _ => 0, fun i => isEmptyElim i⟩) (by simp)
  constructor
  · intro round
    by_contra! h
    let n := Fintype.card I
    have hn' : 0 < n := Fintype.card_pos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
    let e : I ≃ Fin n := Fintype.equivFin I
    let first := e.symm ⟨0, hn'⟩
    let p (k : ℕ) := if h : k < n then e.symm ⟨k, h⟩ else first
    have start : p 0 = first := by simp [p, hn', first]
    have finish : p n = first := by simp [p]
    have total : ∑ k ∈ range n, w (p k) = ∑ i, w i := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => w (p k)) n]
      exact Fintype.sum_equiv e.symm _ _ fun i => by simp [p, i.isLt]
    let δ := ((∑ i, w i) - 1) / n
    have hd : 0 < δ := div_pos (sub_pos.mpr h) hnR
    let s (m : ℕ) := ∑ k ∈ range m, (w (p k) - δ)
    have s0 : s 0 = 0 := by simp [s]
    have sn : s n = 1 := by
      unfold s
      rw [sum_sub_distrib, total, sum_const, card_range, nsmul_eq_mul, mul_comm (n : ℝ)]
      rw [show δ * n = (∑ i, w i) - 1 from div_mul_cancel₀ _ hnR.ne']
      linarith
    let x (i : I) := s (e i).val
    obtain ⟨z, hz⟩ := round x
    let Z (k : ℕ) := if k < n then z (p k) else z first + 1
    have residual (k : ℕ) (hk : k ≤ n) : s k - Z k = x (p k) - (z (p k) : ℝ) := by
      rcases hk.eq_or_lt with rfl | hlt
      · have hx : x first = 0 := by simp [x, first, s0]
        simp [Z, sn, finish, hx]
      · simp [Z, hlt, x, p]
    have step (k : ℕ) (hk : k < n) : Z (k + 1) ≤ Z k := by
      apply Int.lt_add_one_iff.mp
      apply (Int.cast_lt (R := ℝ)).mp
      push_cast
      have inc : s (k + 1) = s k + (w (p k) - δ) := sum_range_succ _ _
      linarith only [hd, inc, residual k hk.le, residual (k + 1) hk, hz (p k) (p (k + 1))]
    have down (k : ℕ) (hk : k ≤ n) : Z k ≤ Z 0 := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (step k hk).trans (ih (Nat.le_of_succ_le hk))
    have impossible := down n le_rfl
    simp [Z, hn', start] at impossible
  · intro hs x
    obtain ⟨a, ha⟩ := exists_weighted_rounding w hw hs x
    refine ⟨fun i => ⌊x i - x a⌋, fun i j => ?_⟩
    have hi := ha i
    have hj := Int.fract_nonneg (x j - x a)
    unfold Int.fract at hi hj
    linarith

end MathlibExt.Analysis.Approximation
