/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MinusculeConsecutiveRoots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The cubic straddles the interior root of the quadratic and shares its zero endpoint -/

open MetaMathlibExt Polynomial

private noncomputable abbrev N (n : ℕ) : ℝ[X] := (minusculePolynomialA n).map (algebraMap ℚ ℝ)

-- At the interior root of N₃, the cubic is nonzero, whereas the endpoint zero is common.
private lemma cubic_values : (N 4).eval (-1) = 16 ∧ (N 4).eval 0 = 0 := by
  norm_num [N, minusculePolynomialA, show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, eval_add, eval_mul, Nat.choose]

example : ∃ u v : ℝ, (N 4).eval u = 0 ∧ (N 4).eval v = 0 ∧ u < -1 ∧ -1 < v ∧ v < 0 := by
  obtain ⟨c, d, r, s, hc, hd, _, hs, hr, he, gap⟩ :=
    minusculePolynomialA_interlaces_succ 3 (by decide)
  have atRoot (i : Fin 3) : (N 4).eval (r i) = 0 := by
    change (N 4) = _ at hr; rw [hr, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp), mul_zero]
  have atQuad (x : ℝ) (hx : x = -1 ∨ x = 0) : x = s 0 ∨ x = s 1 := by
    have val : (N 3).eval x = 0 := by
      rcases hx with rfl | rfl <;> norm_num [N, minusculePolynomialA_three]
    change (N 3) = _ at he
    rw [he] at val
    change eval x (C d * ∏ i : Fin 2, (X - C (s i))) = 0 at val
    simp only [Fin.prod_univ_two, eval_mul, eval_C, eval_sub,
      eval_X, mul_eq_zero, hd, false_or, sub_eq_zero] at val
    exact val
  have sorted := hs (show (0 : Fin (3 - 1)) ≤ 1 by decide)
  have s0 := atQuad (-1) (.inl rfl); have s1 := atQuad 0 (.inr rfl)
  have vals : s 0 = -1 ∧ s 1 = 0 := by
    rcases s0 with e | e <;> rcases s1 with f | f <;> constructor <;> linarith
  have a := gap 0 (by decide)
  change r 0 ≤ s 0 ∧ s 0 ≤ r 1 at a
  have ne (i : Fin 3) : r i ≠ -1 := fun h => by
    have hz := atRoot i; rw [h, cubic_values.1] at hz; norm_num at hz
  -- The interlacing inequality alone permits the upper witness to be the shared zero.
  -- The cubic changes sign strictly between -1 and -1/4, so it has a negative root there.
  have hv : (N 4).eval (-1/4) < 0 := by
    norm_num [N, minusculePolynomialA, show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, eval_add, eval_mul, Nat.choose]
  obtain ⟨v, hvI, hv0⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ -1/4)
    (N 4).continuous.continuousOn
    (show 0 ∈ Set.Ioo _ _ from ⟨hv, by rw [cubic_values.1]; norm_num⟩)
  have left : r 0 < -1 := lt_of_le_of_ne (a.1.trans_eq vals.1) (ne 0)
  have b := gap 1 (by decide)
  change r 1 ≤ s 1 ∧ s 1 ≤ r 2 at b
  have right : 0 ≤ r 2 := vals.2.symm.trans_le b.2
  have neg : v < 0 := hvI.2.trans (by norm_num)
  have hvroots : v = r 0 ∨ v = r 1 ∨ v = r 2 := by
    change N 4 = _ at hr
    change (N 4).eval v = 0 at hv0
    rw [hr] at hv0
    simpa only [Fin.prod_univ_three, eval_mul, eval_C, eval_sub, eval_X, mul_eq_zero, hc,
      false_or, sub_eq_zero, or_assoc] using hv0
  have middle : v = r 1 := hvroots.resolve_left (ne_of_gt (left.trans hvI.1)) |>.resolve_right
    (ne_of_lt (neg.trans_le right))
  exact ⟨r 0, r 1, atRoot 0, atRoot 1, left, middle ▸ hvI.1, middle ▸ neg⟩
