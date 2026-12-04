/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ActivityDrivenSIS
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Tests for the DBMF threshold of the activity-driven SIS epidemic

Witnesses for `dbmf_threshold`, all on `n = 3` nodes:

* two classes of degrees `1` and `2`, fractions `1/2` and `1/2`, `π_S = (1/2, 1)`,
  `π_X = (8/9, 1/4)` and `β = 8/49` satisfy every hypothesis, with
  `β n (d_avg + d_max) / (n - 1) = 6/7` and `B = [[1/7, 3/28], [12/49, 12/49]]`;
  * for `δ = 1/7`, `F = [[1, 3/28], [12/49, 54/49]]` has `ρ(F) ≥ 31/28 > 1`, the extra condition
    holds with equality, the endemic equilibrium is `(1/2, 2/3)`, and the orbit from `(1, 0)`
    tends to it;
  * for `δ = 1/2`, `F = [[9/14, 3/28], [12/49, 73/98]]` has `ρ(F) ≤ 97/98 < 1` (Gershgorin), `0`
    is the only equilibrium in the box, and the orbit from `(1, 1)` tends to `0`;
* the critical case `ρ(F) = 1`: one class of degree `1`, `π = 1`, `β = 1/9` and `δ = 1/4` give
  `F = 1` and the map `x ↦ x - x² / 4`; every orbit from `[0, 1]` tends to `0`, but from every
  negative state `-a` the orbit reaches `‖x‖ ≥ 1`, so `0` is not Lyapunov stable in `ℝ`;
* the source's condition: one class of degree `1`, `π = 1`, `β = 1/2` and `δ = 1/10000` give
  `β (d_avg + d_max) = 1` and `β n (d_avg + d_max) / (n - 1) = 3/2`, and the map sends `9/10` to
  `1.00116 > 1`;
* a class with no nodes: classes of degrees `1` and `2` with fractions `1` and `0`, `π = 1`,
  `β = 1/9` and `δ = 1/8` satisfy every hypothesis but `m_d > 0`, and the extra condition;
  `ρ(F) ≥ 9/8 > 1`, `(1/2, 4/7)` is an equilibrium in the box, and the orbit from `(0, 1/2)` is
  `(0, (7/8)^k / 2)`, which tends to `0`.
-/

open Filter Set Matrix
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.ActivityDrivenSIS

open Domains.Biology.Epidemiology.ActivityDrivenSIS
open Domains.Biology.Epidemiology.ActivityDrivenSIS.Parameters

-- Gershgorin: a real matrix whose rows have absolute sums at most `s ≥ 0` has spectral radius at
-- most `s`.
private theorem spectralRadius_le_of_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {s : ℝ} (hs : 0 ≤ s) (hrow : ∀ i, ∑ j, |K i j| ≤ s) :
    spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) ≤ ENNReal.ofReal s := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  have hnorm : ∀ j, ‖(K.map (algebraMap ℝ ℂ)) k j‖ = |K k j| := fun j => by
    simp [Matrix.map_apply, Complex.norm_real]
  have h1 : ‖μ‖ ≤ s := by
    calc ‖μ‖ ≤ ‖μ - (K.map (algebraMap ℝ ℂ)) k k‖ + ‖(K.map (algebraMap ℝ ℂ)) k k‖ :=
          norm_le_norm_sub_add _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, ‖(K.map (algebraMap ℝ ℂ)) k j‖ +
          ‖(K.map (algebraMap ℝ ℂ)) k k‖ := by gcongr
      _ = ∑ j, |K k j| := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ k)]
          exact Finset.sum_congr rfl fun j _ => hnorm j
      _ ≤ s := hrow k
  have h2 : ‖μ‖₊ ≤ s.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs, coe_nnNorm]
    exact h1
  exact ENNReal.coe_le_coe.2 h2

/-! ### Two classes of degrees `1` and `2` -/

-- Two classes on `n = 3` nodes, of degrees `1` and `2` with fractions `1/2` and `1/2`,
-- `π_S = (1/2, 1)`, `π_X = (8/9, 1/4)`, `β = 8/49` and recovery probability `δ`.
private noncomputable def twoClass (δ : ℝ) : Parameters (Fin 2) where
  n := 3
  β := 8 / 49
  δ := δ
  deg := ![1, 2]
  m := ![1 / 2, 1 / 2]
  πS := ![1 / 2, 1]
  πX := ![8 / 9, 1 / 4]

-- Its matrix `B`, for every `δ`.
private theorem twoClass_infectionMatrix (δ : ℝ) :
    (twoClass δ).infectionMatrix = !![1 / 7, 3 / 28; 12 / 49, 12 / 49] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [infectionMatrix, degFrac, twoClass] <;> norm_num

-- Its condition `β n (d_avg + d_max) / (n - 1) = 6/7`, for every `δ`.
private theorem twoClass_row (δ : ℝ) :
    (twoClass δ).β * (twoClass δ).n * ((twoClass δ).avgDegree + (twoClass δ).maxDegree) /
      ((twoClass δ).n - 1) = 6 / 7 := by
  have h1 : (twoClass δ).avgDegree = 3 / 2 := by
    norm_num [twoClass, avgDegree, Fin.sum_univ_two]
  have h2 : (twoClass δ).maxDegree = 2 := rfl
  rw [h1, h2]
  norm_num [twoClass]

-- Its threshold matrix, for every `δ`.
private theorem twoClass_thresholdMatrix (δ : ℝ) :
    (twoClass δ).thresholdMatrix = !![1 - δ + 1 / 7, 3 / 28; 12 / 49, 1 - δ + 12 / 49] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [thresholdMatrix, twoClass_infectionMatrix] <;> simp [twoClass]

-- The hypotheses of `dbmf_threshold` for the two-class parameters with `0 < δ ≤ 1`, in its order.
private theorem twoClass_hyps {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < (twoClass δ).δ ∧ (twoClass δ).δ ≤ 1 ∧ 0 < (twoClass δ).β ∧
      (∀ d, 0 < (twoClass δ).πS d ∧ (twoClass δ).πS d ≤ 1) ∧
      (∀ d, 0 < (twoClass δ).πX d ∧ (twoClass δ).πX d ≤ 1) ∧ (∀ d, 0 < (twoClass δ).m d) ∧
      ∑ d, (twoClass δ).m d = 1 ∧ (∀ d, (twoClass δ).deg d < (twoClass δ).n) ∧
      (twoClass δ).β * (twoClass δ).n * ((twoClass δ).avgDegree + (twoClass δ).maxDegree) /
        ((twoClass δ).n - 1) ≤ 1 := by
  refine ⟨hδ, hδ1, by norm_num [twoClass], fun d => ?_, fun d => ?_, fun d => ?_, ?_, fun d => ?_,
    by rw [twoClass_row]; norm_num⟩
  · fin_cases d <;> norm_num [twoClass]
  · fin_cases d <;> norm_num [twoClass]
  · fin_cases d <;> norm_num [twoClass]
  · norm_num [twoClass, Fin.sum_univ_two]
  · fin_cases d <;> simp [twoClass]

-- `(1/2, 2/3)` is an equilibrium for `δ = 1/7`.
private theorem twoClass_endemic :
    (twoClass (1 / 7)).dbmfMap ![1 / 2, 2 / 3] = ![1 / 2, 2 / 3] := by
  ext i
  fin_cases i <;> simp only [dbmfMap, twoClass_infectionMatrix] <;>
    simp [mulVec, dotProduct, Fin.sum_univ_two, twoClass] <;> norm_num

-- For `δ = 1/7`, `ρ(F) ≥ 31/28 > 1`: `F (1, 1) = (31/28, 66/49) ≥ (31/28) (1, 1)`.
private theorem twoClass_one_lt_rho :
    1 < spectralRadius ℂ ((twoClass (1 / 7)).thresholdMatrix.map (algebraMap ℝ ℂ)) := by
  refine lt_of_lt_of_le (ENNReal.one_lt_ofReal.2 (by norm_num : (1 : ℝ) < 31 / 28)) ?_
  refine le_spectralRadius_of_smul_le_mulVec (z := fun _ => 1) (fun i j => ?_)
    (fun _ => zero_le_one) (fun h => ?_) (by norm_num) (fun i => ?_)
  · rw [twoClass_thresholdMatrix]
    fin_cases i <;> fin_cases j <;> norm_num
  · have := congrFun h 0
    norm_num at this
  · rw [twoClass_thresholdMatrix]
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- For `δ = 1/7`, above the threshold and with `δ + β n (d_avg + d_max) / (n - 1) = 1`,
`dbmf_threshold` makes `(1/2, 2/3)` the endemic equilibrium, and the orbit from `(1, 0)` tends to
it. -/
example : Tendsto (fun k => (twoClass (1 / 7)).dbmfMap^[k] ![1, 0]) atTop
    (𝓝 ![1 / 2, 2 / 3]) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := twoClass_hyps (by norm_num : (0 : ℝ) < 1 / 7)
    (by norm_num)
  obtain ⟨xs, -, hfix, hstab⟩ := (dbmf_threshold _ h1 h2 h3 h4 h5 h6 h7 h8 h9).2.2
    twoClass_one_lt_rho
  have hbox : ![(1 : ℝ) / 2, 2 / 3] ∈ Icc (0 : Fin 2 → ℝ) 1 := by
    constructor <;> intro i <;> fin_cases i <;> norm_num
  have hxs : ![(1 : ℝ) / 2, 2 / 3] = xs := by
    refine ((hfix _ hbox).1 twoClass_endemic).resolve_left fun h => ?_
    have := congrFun h 0
    norm_num at this
  have hE : (twoClass (1 / 7)).δ + (twoClass (1 / 7)).β * (twoClass (1 / 7)).n *
      ((twoClass (1 / 7)).avgDegree + (twoClass (1 / 7)).maxDegree) /
        ((twoClass (1 / 7)).n - 1) ≤ 1 := by
    rw [twoClass_row]
    norm_num [twoClass]
  rw [hxs]
  refine (hstab hE).2 _ ?_ fun h => ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  · have := congrFun h 0
    norm_num at this

-- For `δ = 1/2`, `ρ(F) ≤ 97/98 ≤ 1`: the rows of `F = [[9/14, 3/28], [12/49, 73/98]]` sum to `3/4`
-- and `97/98`.
private theorem twoClass_rho_le_one :
    spectralRadius ℂ ((twoClass (1 / 2)).thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1 := by
  refine (spectralRadius_le_of_row (s := 97 / 98) (by norm_num) fun i => ?_).trans
    (ENNReal.ofReal_le_one.2 (by norm_num))
  rw [twoClass_thresholdMatrix]
  fin_cases i <;> norm_num [Fin.sum_univ_two, abs_of_pos]

/-- For `δ = 1/2`, below the threshold, `dbmf_threshold` makes `0` the only equilibrium in the box,
and the orbit from `(1, 1)` tends to `0`. -/
example : (∀ x ∈ Icc (0 : Fin 2 → ℝ) 1, (twoClass (1 / 2)).dbmfMap x = x ↔ x = 0) ∧
    Tendsto (fun k => (twoClass (1 / 2)).dbmfMap^[k] 1) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := twoClass_hyps (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  obtain ⟨hfix, -, hlim⟩ := (dbmf_threshold _ h1 h2 h3 h4 h5 h6 h7 h8 h9).2.1 twoClass_rho_le_one
  exact ⟨hfix, hlim 1 ⟨zero_le_one, le_rfl⟩⟩

/-! ### The critical case `ρ(F) = 1` -/

-- One class on `n = 3` nodes, of degree `1`, with `π_S = π_X = 1`, `β = 1/9` and `δ = 1/4`.
private noncomputable def critical : Parameters (Fin 1) where
  n := 3
  β := 1 / 9
  δ := 1 / 4
  deg := ![1]
  m := ![1]
  πS := ![1]
  πX := ![1]

-- Its matrix `B` is `[[1/4]]`.
private theorem critical_infectionMatrix : critical.infectionMatrix = !![1 / 4] := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [infectionMatrix, degFrac, critical]
  norm_num

-- In its one coordinate the map is `x ↦ x - x² / 4`.
private theorem critical_dbmfMap (x : Fin 1 → ℝ) : critical.dbmfMap x 0 = x 0 - x 0 ^ 2 / 4 := by
  simp only [dbmfMap, critical_infectionMatrix]
  simp [mulVec, dotProduct, critical]
  ring

-- Its threshold matrix is `F = [[1]]`, so `ρ(F) ≤ 1`.
private theorem critical_rho_le_one :
    spectralRadius ℂ (critical.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1 := by
  have hF : critical.thresholdMatrix = !![1] := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [thresholdMatrix, critical_infectionMatrix]
    simp [critical]
  rw [hF]
  refine (spectralRadius_le_of_row (s := 1) zero_le_one fun i => ?_).trans (by simp)
  fin_cases i
  simp

-- The hypotheses of `dbmf_threshold` for the critical parameters, in its order.
private theorem critical_hyps :
    0 < critical.δ ∧ critical.δ ≤ 1 ∧ 0 < critical.β ∧
      (∀ d, 0 < critical.πS d ∧ critical.πS d ≤ 1) ∧ (∀ d, 0 < critical.πX d ∧ critical.πX d ≤ 1) ∧
      (∀ d, 0 < critical.m d) ∧ ∑ d, critical.m d = 1 ∧ (∀ d, critical.deg d < critical.n) ∧
      critical.β * critical.n * (critical.avgDegree + critical.maxDegree) /
        (critical.n - 1) ≤ 1 := by
  have h1 : critical.avgDegree = 1 := by norm_num [critical, avgDegree]
  have h2 : critical.maxDegree = 1 := rfl
  refine ⟨by norm_num [critical], by norm_num [critical], by norm_num [critical], fun d => ?_,
    fun d => ?_, fun d => ?_, by norm_num [critical], fun d => ?_, ?_⟩
  · fin_cases d; norm_num [critical]
  · fin_cases d; norm_num [critical]
  · fin_cases d; norm_num [critical]
  · fin_cases d; simp [critical]
  · rw [h1, h2]
    norm_num [critical]

/-- At `ρ(F) = 1`, `dbmf_threshold` makes every orbit from the box `[0, 1]` tend to `0`. -/
example {x : Fin 1 → ℝ} (hx : x ∈ Icc (0 : Fin 1 → ℝ) 1) :
    Tendsto (fun k => critical.dbmfMap^[k] x) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := critical_hyps
  exact (dbmf_threshold _ h1 h2 h3 h4 h5 h6 h7 h8 h9).2.1 critical_rho_le_one |>.2.2 x hx

-- Along the orbit from the negative state `-a`, the coordinate is at most `-a - k a² / 4`.
private theorem critical_iterate_le {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (critical.dbmfMap^[k] fun _ => -a) 0 ≤ -a - k * a ^ 2 / 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', critical_dbmfMap]
    set u := (critical.dbmfMap^[k] fun _ => -a) 0
    have hu : u ≤ -a := ih.trans (by have := k.cast_nonneg (α := ℝ); nlinarith)
    have : a ^ 2 ≤ u ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ -u - a) ha.le]
    push_cast
    nlinarith

/-- At `ρ(F) = 1`, `0` is not Lyapunov stable in `ℝ`: arbitrarily close to `0` there are
negative states whose orbits reach norm at least `1`. -/
example : ¬ ∀ ε > 0, ∃ η > 0, ∀ x : Fin 1 → ℝ, ‖x‖ < η → ∀ k, ‖critical.dbmfMap^[k] x‖ < ε := by
  intro h
  obtain ⟨η, hη, hst⟩ := h 1 one_pos
  have ha : 0 < η / 2 := half_pos hη
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / (η / 2) ^ 2)
  have hnorm : ‖(fun _ => -(η / 2) : Fin 1 → ℝ)‖ < η := by
    rw [pi_norm_const, norm_neg, Real.norm_eq_abs, abs_of_pos ha]
    linarith
  have h1 := hst _ hnorm k
  have h2 := critical_iterate_le ha k
  have h3 := norm_le_pi_norm (critical.dbmfMap^[k] fun _ => -(η / 2)) 0
  rw [Real.norm_eq_abs] at h3
  have hk' : 1 < (k : ℝ) * (η / 2) ^ 2 / 4 := by
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  have := neg_abs_le ((critical.dbmfMap^[k] fun _ => -(η / 2)) 0)
  linarith

/-! ### The source's condition does not keep the box invariant -/

-- One class on `n = 3` nodes, of degree `1`, with `π_S = π_X = 1`, `β = 1/2` and
-- `δ = 1/10000`.
private noncomputable def sourceCondition : Parameters (Fin 1) where
  n := 3
  β := 1 / 2
  δ := 1 / 10000
  deg := ![1]
  m := ![1]
  πS := ![1]
  πX := ![1]

-- Its matrix `B` is `[[9/8]]`.
private theorem sourceCondition_infectionMatrix : sourceCondition.infectionMatrix = !![9 / 8] := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [infectionMatrix, degFrac, sourceCondition]
  norm_num

/-- Here `β (d_avg + d_max) = 1`, so the source's condition `β (d_avg + d_max) ≤ 1` holds, but the
map sends `9/10` to `1.00116 > 1`; the condition `β n (d_avg + d_max) / (n - 1) ≤ 1` fails, as the
left side is `3/2`. -/
example : sourceCondition.β * (sourceCondition.avgDegree + sourceCondition.maxDegree) = 1 ∧
    sourceCondition.dbmfMap (fun _ => 9 / 10) 0 = 100116 / 100000 ∧
    sourceCondition.β * sourceCondition.n *
      (sourceCondition.avgDegree + sourceCondition.maxDegree) / (sourceCondition.n - 1) =
        3 / 2 := by
  have h1 : sourceCondition.avgDegree = 1 := by norm_num [sourceCondition, avgDegree]
  have h2 : sourceCondition.maxDegree = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h2]
    norm_num [sourceCondition]
  · simp only [dbmfMap, sourceCondition_infectionMatrix]
    simp [mulVec, dotProduct, sourceCondition]
    norm_num
  · rw [h1, h2]
    norm_num [sourceCondition]

/-! ### A class with no nodes -/

-- Two classes on `n = 3` nodes, of degrees `1` and `2` with fractions `1` and `0`,
-- `π_S = π_X = 1`, `β = 1/9` and `δ = 1/8`.
private noncomputable def emptyClass : Parameters (Fin 2) where
  n := 3
  β := 1 / 9
  δ := 1 / 8
  deg := ![1, 2]
  m := ![1, 0]
  πS := ![1, 1]
  πX := ![1, 1]

-- Its matrix `B` is `[[1/4, 0], [1/3, 0]]`.
private theorem emptyClass_infectionMatrix :
    emptyClass.infectionMatrix = !![1 / 4, 0; 1 / 3, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [infectionMatrix, degFrac, emptyClass] <;> norm_num

-- In its coordinates the map is `(x₀, x₁) ↦ (7/8 x₀ + (1 - x₀) x₀ / 4,
-- 7/8 x₁ + (1 - x₁) x₀ / 3)`.
private theorem emptyClass_dbmfMap (x : Fin 2 → ℝ) :
    emptyClass.dbmfMap x = ![7 / 8 * x 0 + (1 - x 0) * (x 0 / 4),
      7 / 8 * x 1 + (1 - x 1) * (x 0 / 3)] := by
  ext i
  fin_cases i <;> simp only [dbmfMap, emptyClass_infectionMatrix] <;>
    simp [mulVec, dotProduct, Fin.sum_univ_two, emptyClass] <;> ring

/-- Every hypothesis of `dbmf_threshold` but `m_d > 0` holds here, and so does
`δ + β n (d_avg + d_max) / (n - 1) ≤ 1` (the two conditions are `1/2 ≤ 1` and `5/8 ≤ 1`), while
the second class has no nodes. -/
example : 0 < emptyClass.δ ∧ emptyClass.δ ≤ 1 ∧ 0 < emptyClass.β ∧
    (∀ d, 0 < emptyClass.πS d ∧ emptyClass.πS d ≤ 1) ∧
    (∀ d, 0 < emptyClass.πX d ∧ emptyClass.πX d ≤ 1) ∧ emptyClass.m 1 = 0 ∧
    ∑ d, emptyClass.m d = 1 ∧ (∀ d, emptyClass.deg d < emptyClass.n) ∧
    emptyClass.β * emptyClass.n * (emptyClass.avgDegree + emptyClass.maxDegree) /
      (emptyClass.n - 1) = 1 / 2 ∧
    emptyClass.δ + emptyClass.β * emptyClass.n * (emptyClass.avgDegree + emptyClass.maxDegree) /
      (emptyClass.n - 1) = 5 / 8 := by
  have h1 : emptyClass.avgDegree = 1 := by norm_num [emptyClass, avgDegree, Fin.sum_univ_two]
  have h2 : emptyClass.maxDegree = 2 := rfl
  refine ⟨by norm_num [emptyClass], by norm_num [emptyClass], by norm_num [emptyClass],
    fun d => ?_, fun d => ?_, rfl, by norm_num [emptyClass, Fin.sum_univ_two], fun d => ?_, ?_, ?_⟩
  · fin_cases d <;> norm_num [emptyClass]
  · fin_cases d <;> norm_num [emptyClass]
  · fin_cases d <;> simp [emptyClass]
  · rw [h1, h2]
    norm_num [emptyClass]
  · rw [h1, h2]
    norm_num [emptyClass]

/-- Here `ρ(F) ≥ 9/8 > 1`, as `F = [[9/8, 0], [1/3, 7/8]]` maps `(3, 4)` to `(9/8) (3, 4)`; the
state `(1/2, 4/7)` of the box is an equilibrium; and the orbit from `(0, 1/2)` is
`(0, (7/8)^k / 2)`, which tends to `0`. -/
example : 1 < spectralRadius ℂ (emptyClass.thresholdMatrix.map (algebraMap ℝ ℂ)) ∧
    emptyClass.dbmfMap ![1 / 2, 4 / 7] = ![1 / 2, 4 / 7] ∧
    Tendsto (fun k => emptyClass.dbmfMap^[k] ![0, 1 / 2]) atTop (𝓝 0) := by
  have hF : emptyClass.thresholdMatrix = !![9 / 8, 0; 1 / 3, 7 / 8] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [thresholdMatrix, emptyClass_infectionMatrix] <;>
      simp [emptyClass] <;> norm_num
  have horbit : ∀ k, emptyClass.dbmfMap^[k] ![0, 1 / 2] = ![0, (7 / 8) ^ k / 2] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, emptyClass_dbmfMap]
      ext i
      fin_cases i
      · simp
      · simp
        ring
  refine ⟨?_, ?_, ?_⟩
  · refine lt_of_lt_of_le (ENNReal.one_lt_ofReal.2 (by norm_num : (1 : ℝ) < 9 / 8)) ?_
    rw [hF]
    refine le_spectralRadius_of_smul_le_mulVec (z := ![3, 4]) (fun i j => ?_) (fun i => ?_)
      (fun h => ?_) (by norm_num) (fun i => ?_)
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> norm_num
    · have := congrFun h 0
      norm_num at this
    · fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [emptyClass_dbmfMap]
    ext i
    fin_cases i <;> norm_num
  · simp_rw [horbit]
    have h78 : Tendsto (fun k : ℕ => ((7 : ℝ) / 8) ^ k / 2) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8)
        (by norm_num)).div_const 2
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · simp
    · simpa using h78

end DomainsTest.Biology.Epidemiology.ActivityDrivenSIS
