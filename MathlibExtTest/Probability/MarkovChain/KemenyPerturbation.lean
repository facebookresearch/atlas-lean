/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.KemenyPerturbation
import Mathlib.Tactic

/-!
# Periodic and nonperiodic two-state chains

Only the outgoing row at zero changes. With a signed reference row, the stationary target time
at the halfway transition rule is not the arithmetic mean of its endpoint values.
-/

namespace MathlibExtTest.KemenyPerturbation

open Matrix StochasticMatrix

private abbrev Param := Set.Ioc (0 : ℝ) 1

private noncomputable def chain (p : Param) : StochasticMatrix 1 where
  prob := !![1 - p.val, p.val; 1, 0]
  nonneg i j := by
    fin_cases i <;> fin_cases j <;> simp [sub_nonneg.mpr p.property.2, p.property.1.le]
  row_sum i := by fin_cases i <;> simp [Fin.sum_univ_two]

private noncomputable def stat (p : Param) : Distribution 1 where
  val := ![(1 + p.val)⁻¹, p.val / (1 + p.val)]
  nonneg i := by fin_cases i <;> simp <;> positivity [p.property.1]
  sum_one := by
    simp [Fin.sum_univ_two]; field_simp [show 1 + p.val ≠ 0 by linarith [p.property.1]]

private lemma stat_ok (p : Param) : (chain p).IsStationary (stat p) := by
  intro j
  fin_cases j <;> simp [stat, chain, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]
  field_simp [show 1 + p.val ≠ 0 by linarith [p.property.1]]; ring

private lemma irreducible (p : Param) : (chain p).IsIrreducible := by
  intro i j; fin_cases i <;> fin_cases j
  · refine ⟨2, by decide, ?_⟩
    simp [matPow, chain, Fin.sum_univ_two]; nlinarith [sq_nonneg (1 - p.val), p.property.1]
  · exact ⟨1, by decide, by simpa [matPow, chain, Fin.sum_univ_two] using p.property.1⟩
  · exact ⟨1, by decide, by norm_num [matPow, chain, Fin.sum_univ_two]⟩
  · exact ⟨2, by decide, by simpa [matPow, chain, Fin.sum_univ_two] using p.property.1⟩

private noncomputable def ref : Fin 2 → ℝ := ![2, -1]

private lemma fund (p : Param) : (chain p).referenceFundamental ref =
    !![0, 1; -(1 + p.val)⁻¹, (2 + p.val) / (1 + p.val)] := by
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [chain, ref, Matrix.mul_apply, Fin.sum_univ_two, toMatrix, Matrix.vecMulVec,
      Matrix.one_apply] <;>
    field_simp [show 1 + p.val ≠ 0 by linarith [p.property.1]] <;> ring

private lemma time (p : Param) (i : Fin 2) : (chain p).targetTime (stat p) i = (1 + p.val)⁻¹ := by
  have h := targetTime_eq_trace (chain p) (irreducible p) (stat p) (stat_ok p) ref
    (by change ∑ j : Fin 2, ref j = 1; norm_num [ref, Fin.sum_univ_two]) i
  rw [h, fund]; simp [Matrix.trace, Fin.sum_univ_two, Matrix.diag]
  field_simp [show 1 + p.val ≠ 0 by linarith [p.property.1]]; ring

example (x y z : Fin 2) :
    let p : Param := ⟨1, by constructor <;> norm_num⟩
    let q : Param := ⟨1 / 2, by constructor <;> norm_num⟩
    let m : Param := ⟨3 / 4, by constructor <;> norm_num⟩
    let h : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
    let T := (chain p).interpolate (chain q) h
    T.targetTime (stat m) z = 4 / 7 ∧
      T.targetTime (stat m) z < ((chain p).targetTime (stat p) x +
        (chain q).targetTime (stat q) y) / 2 := by
  dsimp only
  let p : Param := ⟨1, by constructor <;> norm_num⟩
  let q : Param := ⟨1 / 2, by constructor <;> norm_num⟩
  let m : Param := ⟨3 / 4, by constructor <;> norm_num⟩
  let h : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  have mid : (chain p).interpolate (chain q) h = chain m := by
    unfold interpolate chain; congr 1; funext i j
    fin_cases i <;> fin_cases j <;> norm_num [h, p, q, m]
  change ((chain p).interpolate (chain q) h).targetTime (stat m) z = _ ∧ _
  rw [mid]; norm_num [time, p, q, m]

-- The denominator times the measured change is the signed numerator, even at the periodic
-- endpoint. The two stationary target distributions need not agree.
example (p q : Param) :
    let u : Fin 2 → ℝ := ![1, 0]
    let v : Fin 2 → ℝ := ![p.val - q.val, q.val - p.val]
    let Z := (chain p).referenceFundamental ref
    0 < 1 - v ⬝ᵥ (Z *ᵥ u) ∧
      (((1 + q.val)⁻¹ - (1 + p.val)⁻¹) * (1 - v ⬝ᵥ (Z *ᵥ u))) = (v ᵥ* Z) ⬝ᵥ (Z *ᵥ u) := by
  dsimp only
  let u : Fin 2 → ℝ := ![1, 0]
  let v : Fin 2 → ℝ := ![p.val - q.val, q.val - p.val]
  have step : (chain q).toMatrix = (chain p).toMatrix + vecMulVec u v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chain, u, v, toMatrix, vecMulVec]
  have hr : ∑ j : Fin 2, ref j = 1 := by norm_num [ref, Fin.sum_univ_two]
  have pos := rankOne_denominator_pos step (irreducible p) (irreducible q) ref hr
  have changeTime := targetTime_sub_rankOne step (irreducible p) (irreducible q)
    (stat p) (stat q) (stat_ok p) (stat_ok q) ref hr 0 1
  rw [time, time] at changeTime
  exact ⟨pos, (eq_div_iff pos.ne').mp changeTime⟩

-- Apply the interpolation theorem itself at every t. The stationary target row at t need
-- not be computed: the rank-one denominator reduces to the ratio of the endpoint rates.
example (p q : Param) (t : Set.Icc (0 : ℝ) 1) (ρ : Distribution 1)
    (hρ : ((chain p).interpolate (chain q) t).IsStationary ρ) (x : Fin 2) :
    ((chain p).interpolate (chain q) t).targetTime ρ x =
      (1 + (1 - t.val) * p.val + t.val * q.val)⁻¹ := by
  let u : Fin 2 → ℝ := ![1, 0]
  let v : Fin 2 → ℝ := ![p.val - q.val, q.val - p.val]
  have step : (chain q).toMatrix = (chain p).toMatrix + vecMulVec u v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chain, u, v, toMatrix, vecMulVec]
  have hr : ∑ j : Fin 2, ref j = 1 := by norm_num [ref, Fin.sum_univ_two]
  have den : 1 - v ⬝ᵥ ((chain p).referenceFundamental ref *ᵥ u) = (1 + q.val) / (1 + p.val) := by
    rw [fund]; simp [u, v, dotProduct, mulVec, Fin.sum_univ_two]
    field_simp [show 1 + p.val ≠ 0 by linarith [p.property.1]]; ring
  have eq := targetTime_interpolate step (irreducible p) (irreducible q) (stat p) (stat q)
    (stat_ok p) (stat_ok q) ref hr t ρ hρ 0 1 x
  dsimp only at eq; rw [den, time, time] at eq
  rw [eq]
  have hp : 0 < 1 + p.val := by linarith [p.property.1]
  have hq : 0 < 1 + q.val := by linarith [q.property.1]
  have hm : 0 < 1 + (1 - t.val) * p.val + t.val * q.val := by
    linarith [mul_nonneg (sub_nonneg.mpr t.property.2) p.property.1.le,
      mul_nonneg t.property.1 q.property.1.le]
  have hlin : 0 < (1 - t.val) * (1 + p.val) + t.val * (1 + q.val) := by linarith
  field_simp [hp.ne', hq.ne', hm.ne', hlin.ne']; ring

end MathlibExtTest.KemenyPerturbation
