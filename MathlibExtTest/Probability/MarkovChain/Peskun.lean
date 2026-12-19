/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.Peskun
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict improvement, equality, periodicity and the finite-horizon distinction -/

noncomputable section
open Finset MeasureTheory ProbabilityTheory Matrix StochasticMatrix
open MathlibExt.Probability.Peskun
open MathlibExt.Probability.AbsoluteSpectralGap (weightedPairing_eq_sum)
open scoped Matrix
namespace MathlibExtTest.Peskun

private def u2 : Distribution 1 := ⟨fun _ ↦ 1 / 2, by intro; norm_num, by norm_num⟩
private def flips (p : ℝ) (hp : p ∈ Set.Ioc 0 1) : StochasticMatrix 1 where
  prob i j := if i = j then 1 - p else p
  nonneg i j := by split_ifs; exact sub_nonneg.mpr hp.2; exact hp.1.le
  row_sum i := by fin_cases i <;> norm_num [Fin.sum_univ_succ]
private def sign : Fin 2 → ℝ := ![1, -1]
private lemma flips_rate (p : ℝ) (hp : p ∈ Set.Ioc 0 1) :
    rate (flips p hp) u2 sign = (1 - p) / p := by
  let g (i : Fin 2) := sign i / (2 * p)
  have pot : IsPotential (flips p hp) sign g := by
    intro i; fin_cases i <;> norm_num [flips, sign, g, Fin.sum_univ_succ] <;>
      field_simp [hp.1.ne'] <;> ring
  have bal : (flips p hp).DetailedBalance u2 := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  rw [rate_eq _ _ bal pot]; simp only [coefficient, weightedPairing_eq_sum]
  norm_num [Fin.sum_univ_succ, u2, g, sign]; field_simp [hp.1.ne']; ring
example : rate (flips (1 / 4) (by constructor <;> norm_num)) u2 sign = 3 ∧
    rate (flips (1 / 2) (by constructor <;> norm_num)) u2 sign = 1 ∧
    rate (flips 1 (by constructor <;> norm_num)) u2 sign = 0 := by simp_rw [flips_rate]; norm_num

private def u3 : Distribution 2 := ⟨fun _ ↦ 1 / 3, by intro; norm_num, by norm_num⟩
private def refresh : StochasticMatrix 2 where
  prob _ _ := 1 / 3
  nonneg _ _ := by norm_num
  row_sum _ := by norm_num
private def faster : StochasticMatrix 2 where
  prob := ![![0, 2 / 3, 1 / 3], ![2 / 3, 0, 1 / 3], ![1 / 3, 1 / 3, 1 / 3]]
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  row_sum i := by fin_cases i <;> norm_num [Fin.sum_univ_succ]
private lemma ir : refresh.IsIrreducible := by
  intro i j; exact ⟨1, by decide, by simp [matPow, refresh]⟩
private lemma br : refresh.DetailedBalance u3 := by intro i j; rfl
private lemma bq : faster.DetailedBalance u3 := by intro i j; fin_cases i <;> fin_cases j <;> rfl
private lemma leq : OffDiagonalLE refresh faster := by
  intro i j ne; fin_cases i <;> fin_cases j <;> norm_num [refresh, faster] at *
private def flat : Fin 3 → ℝ := ![1, 1, -2]
private def diff : Fin 3 → ℝ := ![1, -1, 0]

-- A strictly increased edge need not improve every nonconstant observable. The
-- equality criterion is exercised directly, using the faster chain's potential.
example : rate refresh u3 flat = 2 ∧ rate faster u3 flat = 2 ∧ rate refresh u3 diff = 2 / 3 ∧
    rate faster u3 diff = 2 / 15 := by
  have hq : IsPotential faster flat flat := by
    intro i; fin_cases i <;> norm_num [flat, faster, Fin.sum_univ_succ]
  have same := (rate_eq_iff refresh faster u3 ir br bq leq hq).mpr
    (by
      intro i j ne inc
      fin_cases i <;> fin_cases j <;> norm_num [refresh, faster, flat] at *)
  let h : Fin 3 → ℝ := ![3 / 5, -(3 / 5), 0]
  have hr : IsPotential refresh diff diff := by
    intro i; fin_cases i <;> norm_num [refresh, diff, Fin.sum_univ_succ]
  have hs : IsPotential faster diff h := by
    intro i; fin_cases i <;> norm_num [faster, diff, h, Fin.sum_univ_succ]
  rw [same, rate_eq _ _ bq hq, rate_eq _ _ br hr, rate_eq _ _ bq hs]
  norm_num [coefficient, weightedPairing_eq_sum, u3, flat, diff, h, Fin.sum_univ_succ]

-- With observable (4,3,-7), raising the 0–1 move from 1/4 to 1/2 lowers the
-- limiting rate from 130 to 118, but raises the three-step variance by 1/2.
private def slow : StochasticMatrix 2 where
  prob := ![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 3 / 4, 0], ![1 / 4, 0, 3 / 4]]
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  row_sum i := by fin_cases i <;> norm_num [Fin.sum_univ_succ]
private def quick : StochasticMatrix 2 where
  prob := ![![1 / 4, 1 / 2, 1 / 4], ![1 / 2, 1 / 2, 0], ![1 / 4, 0, 3 / 4]]
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  row_sum i := by fin_cases i <;> norm_num [Fin.sum_univ_succ]
private def obs : Fin 3 → ℝ := ![4, 3, -7]
private def g : Fin 3 → ℝ := ![0, 12, -28]
private def h : Fin 3 → ℝ := ![0, 6, -28]
private def evolve (P : StochasticMatrix 2) (a : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => a
  | k + 1 => P.toMatrix *ᵥ evolve P a k
private lemma powact (P : StochasticMatrix 2) (a : Fin 3 → ℝ) (k : ℕ) :
    P.toMatrix ^ k *ᵥ a = evolve P a k := by
  induction k with
  | zero => simp [evolve]
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih]; rfl
private lemma exact3 (P : StochasticMatrix 2) (b : P.DetailedBalance u3) (a : Fin 3 → ℝ)
    (ha : IsPotential P obs a) :
    variance (total obs 3) (law P u3) = 3 * coefficient u3 obs a +
      2 * (∑ i, u3.val i * a i * ((evolve P a 4) i)-
        ∑ i, u3.val i * a i * (P.toMatrix *ᵥ a) i) := by
  rw [variance_exact _ _ b ha]; simp only [weightedPairing_eq_sum, powact]; rfl
example : OffDiagonalLE slow quick ∧ rate slow u3 obs = 130 ∧ rate quick u3 obs = 118 ∧
    variance (total obs 3) (law slow u3) = 607 / 4 ∧
      variance (total obs 3) (law quick u3) = 609 / 4 := by
  have bp : slow.DetailedBalance u3 := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  have bq : quick.DetailedBalance u3 := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  have pg : IsPotential slow obs g := by
    intro i; fin_cases i <;> norm_num [slow, obs, g, Fin.sum_univ_succ]
  have qh : IsPotential quick obs h := by
    intro i; fin_cases i <;> norm_num [quick, obs, h, Fin.sum_univ_succ]
  refine ⟨?_, ?_⟩
  · intro i j ne; fin_cases i <;> fin_cases j <;> norm_num [slow, quick] at *
  · rw [rate_eq _ _ bp pg, rate_eq _ _ bq qh, exact3 _ bp _ pg, exact3 _ bq _ qh]
    norm_num [coefficient, weightedPairing_eq_sum, evolve, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, StochasticMatrix.toMatrix, slow, quick, u3, obs, g, h]

end MathlibExtTest.Peskun
