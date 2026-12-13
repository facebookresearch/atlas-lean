/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.SecularRootStability
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

open Finset Set Polynomial

-- Jiří Lebl, Basic Analysis I, v6.3, §4.2, Exercise 4.2.11, p. 170. The hint is to assume
-- two distinct zeros and apply Rolle's theorem between them; the endpoint values of the
-- derivative are not needed for the contradiction.
example (P : ℝ[X]) {a b : ℝ} (_ha : P.derivative.eval a = 0) (_hb : P.derivative.eval b = 0)
    (hgap : ∀ x ∈ Ioo a b, P.derivative.eval x ≠ 0) :
    (Ioo a b ∩ {x | P.eval x = 0}).Subsingleton := by
  have no_pair {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hlt : x < y)
      (h : P.eval x = P.eval y) : False := by
    have hc : Continuous (fun t => P.eval t) :=
      continuous_iff_continuousAt.mpr fun t => (P.hasDerivAt t).continuousAt
    obtain ⟨c, hmem, he⟩ := exists_deriv_eq_zero hlt hc.continuousOn h
    exact hgap c ⟨hx.1.trans hmem.1, hmem.2.trans hy.2⟩ (P.deriv.symm.trans he)
  intro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  rcases lt_trichotomy x y with h | h | h
  · exact (no_pair hx hy h (hx'.trans hy'.symm)).elim
  · exact h
  · exact (no_pair hy hx h (hy'.trans hx'.symm)).elim

-- Conversely, for a product with distinct real zeros a pole gap contains exactly one
-- critical point: inside the gap the logarithmic derivative is the unit-weight secular sum.
example (S : Finset ℝ) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hg : ∀ p ∈ S, p ≤ a ∨ b ≤ p) :
    ∃! x, x ∈ Ioo a b ∧ deriv (fun t => ∏ p ∈ S, (t - p)) x = 0 := by
  classical
  have hh := Real.existsUnique_secular_root S (fun _ => 1) (fun _ _ => zero_lt_one) ha hb hab hg 0
  convert hh using 1; ext x; apply and_congr_right; intro hx
  let P := ∏ p ∈ S, (x - p)
  have hne (i : ℝ) (hi : i ∈ S) : x - i ≠ 0 := by
    rcases hg i hi with l | r
    · exact sub_ne_zero.mpr (l.trans_lt hx.1).ne'
    · exact sub_ne_zero.mpr (hx.2.trans_le r).ne
  have hp : P ≠ 0 := prod_ne_zero_iff.mpr hne
  have hd := (HasDerivAt.fun_finsetProd (u := S) fun p _ => (hasDerivAt_id' x).sub_const p).deriv
  have he : deriv (fun t => ∏ p ∈ S, (t - p)) x = P * ∑ p ∈ S, 1 / (x - p) := by
    rw [hd, mul_sum]; apply sum_congr rfl; intro p hps
    rw [smul_eq_mul, mul_one, one_div, ← div_eq_mul_inv, eq_div_iff (hne p hps)]
    exact prod_erase_mul _ _ hps
  rw [he, mul_eq_zero, or_iff_right hp]

-- Two poles of unequal weight shift by 1 and 3. The root goes from 1/2 to 2, a shift of
-- 3/2 rather than either endpoint shift or the unweighted mean 2.
example : let p (i : Bool) : ℝ := if i then 2 else 0
    let q (i : Bool) : ℝ := if i then 5 else 1
    let w (i : Bool) : ℝ := if i then 3 else 1
    let v (i : Bool) := w i / ((1 / 2 - p i) * (2 - q i))
    (2 : ℝ) - 1 / 2 = (∑ i, v i * (q i - p i)) / ∑ i, v i := by
  intro p q w v
  apply Real.secular_root_displacement univ_nonempty
  · intro i _; cases i <;> norm_num [w]
  · intro i _; cases i <;> norm_num [p, q]
  · norm_num [Fintype.sum_bool, p, q, w]

-- If even one pole moves strictly less than the common upper bound, the upper bound is strict.
example {s : Finset ℕ} {x y B : ℝ} {p q w : ℕ → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hside : ∀ i ∈ s, 0 < (x - p i) * (y - q i))
    (h : ∑ i ∈ s, w i / (x - p i) = ∑ i ∈ s, w i / (y - q i))
    (hb : ∀ i ∈ s, q i - p i ≤ B) {j : ℕ} (hj : j ∈ s) (hlt : q j - p j < B) : y - x < B := by
  obtain ⟨hle, he⟩ := Real.secular_root_displacement_le ⟨j, hj⟩ hw hside h hb
  exact lt_of_le_of_ne hle fun eq => hlt.ne (he.mp eq j hj)

-- Conversely uniform translation gives equality.
example {s : Finset ℕ} (hs : s.Nonempty) {x y B : ℝ} {p q w : ℕ → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hside : ∀ i ∈ s, 0 < (x - p i) * (y - q i))
    (h : ∑ i ∈ s, w i / (x - p i) = ∑ i ∈ s, w i / (y - q i))
    (hb : ∀ i ∈ s, q i - p i = B) : y - x = B :=
  (Real.secular_root_displacement_le hs hw hside h (fun i hi => (hb i hi).le)).2.mpr hb

-- Matching sides matters: with unchanged poles -2,0,2 and positive residues 3,2,3,
-- the two different gaps contain different roots at the very same level.
example : let f (x : ℝ) := 3 / (x + 2) + 2 / x + 3 / (x - 2)
    f (-1) = 0 ∧ f 1 = 0 ∧ (1 : ℝ) - (-1) > 0 := by norm_num
