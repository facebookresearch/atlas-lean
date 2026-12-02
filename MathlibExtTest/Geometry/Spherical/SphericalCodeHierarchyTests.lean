/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Spherical.SphericalCodeHierarchy
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open scoped BigOperators
open MathlibExt.Geometry.SphericalCodeHierarchy

private def a0 (x : ℝ) : Fin 1 → ℝ := fun _ ↦ x
private def b0 : Fin 0 → ℝ := Fin.elim0

-- At level zero both products are empty, and there is one summand.
private lemma weight_zero (a : Fin 1 → ℝ) (b : Fin 0 → ℝ) : lagrangeWeight a b 0 = 1 := by
  rw [lagrangeWeight_eq_prod_erase,
    show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ by decide]
  simp

private lemma spectral_zero (a : Fin 1 → ℝ) (b : Fin 0 → ℝ) :
    2 * gamma a b = 2 * Real.sqrt (a 0 * (1 + a 0)) / (1 + 2 * a 0) := by
  rw [two_mul_gamma_eq_sum, Fin.sum_univ_one, weight_zero, one_mul]

private lemma entropy_zero (a : Fin 1 → ℝ) (b : Fin 0 → ℝ) :
    phi a b = (1 + a 0) * Real.logb 2 (1 + a 0) - a 0 * Real.logb 2 (a 0) := by
  rw [phi_eq_sum_differences]
  simp [show Fin.last 0 = 0 by decide]

example : 2 * gamma (a0 1) b0 = 2 * Real.sqrt 2 / 3 := by
  rw [spectral_zero]
  norm_num [a0]

example : phi (a0 1) b0 = 2 := by
  rw [entropy_zero]
  norm_num [a0, Real.logb_self_eq_one]

private lemma zero_interlaces : Interlacing (a0 0) b0 :=
  Interlacing.of_adjacent le_rfl (fun i ↦ i.elim0) (fun i ↦ i.elim0)

-- $a=(2,0)$ and $b=(1)$ give transformed entries $6,0$ and $2$.
private def a1 : Fin 2 → ℝ := ![2, 0]
private def b1 : Fin 1 → ℝ := ![1]

private lemma one_interlaces : Interlacing a1 b1 := by
  refine Interlacing.of_adjacent ?_ ?_ ?_
  · norm_num [a1, show Fin.last 1 = 1 by decide]
  · intro i
    fin_cases i
    norm_num [a1, b1, show (0 : Fin 1).castSucc = 0 by decide]
  · intro i
    fin_cases i
    norm_num [a1, b1, show (0 : Fin 1).succ = 1 by decide]

private lemma weight_one_left : lagrangeWeight a1 b1 0 = 2 / 3 := by
  rw [lagrangeWeight_eq_prod_erase, Fin.prod_univ_one,
    show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.prod_singleton]
  norm_num [a1, b1]

private lemma weight_one_right : lagrangeWeight a1 b1 1 = 1 / 3 := by
  rw [lagrangeWeight_eq_prod_erase, Fin.prod_univ_one,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.prod_singleton]
  norm_num [a1, b1]

private lemma spectral_one : 2 * gamma a1 b1 = 4 * Real.sqrt 6 / 15 := by
  rw [two_mul_gamma_eq_sum, Fin.sum_univ_two, weight_one_left, weight_one_right]
  norm_num [a1]
  ring

private lemma entropy_one : phi a1 b1 = 3 * Real.logb 2 3 - 4 := by
  rw [phi_eq_sum_differences, Fin.sum_univ_one]
  norm_num [a1, b1, show Fin.last 1 = 1 by decide,
    show (0 : Fin 1).castSucc = 0 by decide, Real.logb_self_eq_one]
  ring

-- Equal neighbors on either side are forbidden even when the last entry is zero.
example : ¬ Interlacing a1 (![2] : Fin 1 → ℝ) := by
  intro h
  have hh := (h.between 0).2
  norm_num [a1, show (0 : Fin 1).castSucc = 0 by decide] at hh

example : ¬ Interlacing a1 (![0] : Fin 1 → ℝ) := by
  intro h
  have hh := (h.between 0).1
  norm_num [a1, show (0 : Fin 1).succ = 1 by decide] at hh

-- At level two the middle weight has *two* factors of opposite sign in both products.
-- $a=(4,2,0)$, $b=(3,1)$: the middle weight is $((-6)\cdot 4)/((-14)\cdot6)=2/7$.
example : lagrangeWeight (![4, 2, 0] : Fin 3 → ℝ) (![3, 1] : Fin 2 → ℝ) 1 = 2 / 7 := by
  rw [lagrangeWeight_eq_prod_erase, Fin.prod_univ_two,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num

-- This explicit level-one tuple is strictly feasible at $s=1/2$.
private lemma one_mem_level : 3 * Real.logb 2 3 - 4 ∈ levelObjectives 1 (1 / 2) := by
  refine mem_levelObjectives_iff.mpr ⟨a1, b1, one_interlaces, ?_, entropy_one.symm⟩
  rw [spectral_one]
  have hsqrt : 2 < Real.sqrt 6 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

-- The hand-computed entropy is positive: $3\log_2 3-4=\log_2 27-\log_2 16>0$.
example : 0 < phi a1 b1 := by
  rw [entropy_one]
  have h := Real.logb_lt_logb (b := 2) (x := (2 : ℝ) ^ 4) (y := (3 : ℝ) ^ 3)
    (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  linarith

-- At the exact spectral boundary the same tuple attains its objective in the closed set.
example : 3 * Real.logb 2 3 - 4 ∈ closedObjectives (4 * Real.sqrt 6 / 15) := by
  exact mem_closedObjectives_iff.mpr ⟨1, a1, b1, one_interlaces, spectral_one.ge, entropy_one.symm⟩

private lemma zero_mem_closed : 0 ∈ closedObjectives 0 := by
  refine mem_closedObjectives_iff.mpr ⟨0, a0 0, b0, zero_interlaces, ?_, ?_⟩
  · rw [spectral_zero]
    norm_num [a0]
  · rw [entropy_zero]
    norm_num [a0]

-- No strictly feasible zero-level tuple at cutoff zero can attain entropy zero.
-- If its sole coordinate $x$ is positive, write the entropy as
-- $\log_2(1+x)+x(\log_2(1+x)-\log_2 x)$ and check both terms directly.
example : (0 : ℝ) ∉ levelObjectives 0 0 := by
  intro hz
  obtain ⟨a, b, hi, hcut, hphi⟩ := mem_levelObjectives_iff.mp hz
  rw [spectral_zero] at hcut
  rw [entropy_zero] at hphi
  let x := a 0
  change 0 < 2 * Real.sqrt (x * (1 + x)) / (1 + 2 * x) at hcut
  change 0 = (1 + x) * Real.logb 2 (1 + x) - x * Real.logb 2 x at hphi
  have hx0 : 0 ≤ x := hi.nonneg 0
  have hx : 0 < x := by
    rcases hx0.eq_or_lt with he | hp
    · simp [← he] at hcut
    · exact hp
  have hlog : 0 < Real.logb 2 (1 + x) := Real.logb_pos (by norm_num) (by linarith)
  have hdiff : 0 ≤ Real.logb 2 (1 + x) - Real.logb 2 x :=
    sub_nonneg.mpr (Real.logb_le_logb_of_le (by norm_num) hx (by linarith))
  nlinarith only [hphi, hlog, mul_nonneg hx.le hdiff]

-- Clients use the public greatest-lower-bound API, not definitional reduction of the rate.
example : interlacedRate (1 : ℕ) (1 / 2) ≤ 3 * Real.logb 2 3 - 4 :=
  (isGLB_interlacedRate_of_nat 1 (by norm_num)).1 one_mem_level

example : interlacedRate ⊤ 0 = 0 := by
  have h := isGLB_interlacedRate_top (s := 0) (by norm_num)
  exact le_antisymm (h.1 zero_mem_closed) (h.2 (zero_mem_lowerBounds_closedObjectives 0))

-- At the level-zero cutoff for $x=1$, strict feasibility forces $x>1$:
-- squaring the cross-multiplied constraint gives $x(1+x)>2$.
-- Hence $\log_2(1+x)\ge 1$, and the other term in the entropy is nonnegative.
example : 1 ≤ interlacedRate (0 : ℕ) (2 * Real.sqrt 2 / 3) := by
  have hsqrt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hs : 2 * Real.sqrt 2 / 3 < 1 := by linarith
  apply (isGLB_interlacedRate_of_nat 0 hs).2
  intro z hz
  obtain ⟨a, b, hi, hcut, hphi⟩ := mem_levelObjectives_iff.mp hz
  rw [spectral_zero] at hcut
  rw [entropy_zero] at hphi
  let x := a 0
  change 2 * Real.sqrt 2 / 3 < 2 * Real.sqrt (x * (1 + x)) / (1 + 2 * x) at hcut
  change z = (1 + x) * Real.logb 2 (1 + x) - x * Real.logb 2 x at hphi
  have hx₀ : 0 ≤ x := hi.nonneg 0
  have hcross : Real.sqrt 2 * (1 + 2 * x) < 3 * Real.sqrt (x * (1 + x)) := by
    have h := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by positivity)).mp hcut
    nlinarith only [h]
  have hsq := (sq_lt_sq₀ (by positivity) (by positivity)).2 hcross
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by positivity : 0 ≤ x * (1 + x))] at hsq
  have hx : 1 < x := by
    by_contra! hle
    have hq : x * (1 + x) ≤ 2 := calc
      _ ≤ 1 * (1 + 1) := mul_le_mul hle (by linarith) (by positivity) zero_le_one
      _ = 2 := by norm_num
    nlinarith only [hsq, hq]
  have hlog : 1 ≤ Real.logb 2 (1 + x) := calc
    1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (1 + x) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hdiff : 0 ≤ Real.logb 2 (1 + x) - Real.logb 2 x :=
    sub_nonneg.mpr (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith))
  nlinarith only [hphi, hlog, mul_nonneg hx₀ hdiff]
