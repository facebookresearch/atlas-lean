/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.StoSOOExpLoss
import CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOOLossTests
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the loss of StoSOO for exponentially decreasing diameters

* A concrete instance of the high-probability bound and of the bound in expectation, with no
  hypothesis left: the dyadic partition of `[0, 1)` with the semi-metric `|x - y|`, the diameters
  `w(h) = 2^{-h-1} = (1/2) (1/2)^h` and `ν = 1`, the objective `f x = 1 - |x - 1/2|`, for which
  `d = 0` and `C = 7` satisfy the `1/3`-near-optimality condition up to `3 w(0)`, `k = 8`, `n = 9`,
  so that `H = ⌊(9/8) ^ (1/2)⌋ = 1`, `m = 1`, `δ = 1/4`, the lexicographic rule, and the noise-free
  stacks `Z x u = f x` on the one-point probability space, with the run of the tests of the loss of
  StoSOO.
* The threshold of the choice of the parameters holds at `n = 2 ^ 30` for `K = 2` and `m = 1`,
  and then `1 ≤ H` and `4 K H m ≤ k`.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOOExpLoss

open Finset unitInterval MeasureTheory Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.StoSOO
open CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOOConcentration
open CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOOLoss

/-! ### A concrete instance on the dyadic partition -/

/-- In `[0, 1)`, a finite set of points of `[a, a + L]`, with `L ≥ 0`, whose distinct points are at
distance at least `r > 0` from each other has at most `L / r + 1` points. -/
theorem card_le_of_mem_Icc {S : Finset (Set.Ico (0 : ℝ) 1)} {a L r : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hmem : ∀ x ∈ S, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ a + L)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ |(x : ℝ) - y|) : (S.card : ℝ) ≤ L / r + 1 := by
  have hinj : Set.InjOn (fun x : Set.Ico (0 : ℝ) 1 ↦ ⌊((x : ℝ) - a) / r⌋₊) S := by
    intro x hx y hy hxy
    by_contra hne
    have hxy' := hS x hx y hy hne
    have hx0 : 0 ≤ ((x : ℝ) - a) / r := div_nonneg (by linarith [(hmem x hx).1]) hr.le
    have hy0 : 0 ≤ ((y : ℝ) - a) / r := div_nonneg (by linarith [(hmem y hy).1]) hr.le
    have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one (((x : ℝ) - a) / r)
    have h3 := Nat.floor_le hy0
    have h4 := Nat.lt_floor_add_one (((y : ℝ) - a) / r)
    simp only at hxy
    rw [hxy] at h1 h2
    have h5 : |((x : ℝ) - a) / r - ((y : ℝ) - a) / r| < 1 :=
      abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr] at h5
    have : (x : ℝ) - a - ((y : ℝ) - a) = x - y := by ring
    rw [this] at h5
    linarith
  have hmaps : ∀ x ∈ S, ⌊((x : ℝ) - a) / r⌋₊ ∈ range (⌊L / r⌋₊ + 1) := by
    intro x hx
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(hmem x hx).2]) hr.le)
  have hc := card_le_card_of_injOn _ hmaps hinj
  rw [card_range] at hc
  have h5 : ((⌊L / r⌋₊ : ℕ) : ℝ) ≤ L / r := Nat.floor_le (div_nonneg hL hr.le)
  have h6 : (S.card : ℝ) ≤ ⌊L / r⌋₊ + 1 := by exact_mod_cast hc
  linarith

/-- The objective `f x = 1 - |x - 1/2|` on `[0, 1)`. -/
noncomputable def tent (x : Set.Ico (0 : ℝ) 1) : ℝ := 1 - |(x : ℝ) - 1 / 2|

/-- The center of the root of the dyadic partition is `1/2`. -/
theorem point_root : ((point dyadic (Node.root : Node 2) : Set.Ico (0 : ℝ) 1) : ℝ) = 1 / 2 := by
  have h := two_pow_mul_dyadicCenter 0 0
  have e : point dyadic (Node.root : Node 2) = dyadicCenter 0 0 := by
    simp only [point, dyadic_center]
    rfl
  rw [e]
  norm_num at h
  linarith

theorem tent_le (x : Set.Ico (0 : ℝ) 1) : tent x ≤ tent (point dyadic Node.root) := by
  simp only [tent, point_root, sub_self, abs_zero, sub_zero]
  linarith [abs_nonneg ((x : ℝ) - 1 / 2)]

/-- The objective is locally smooth around its maximizer `1/2` for `|x - y|`. -/
theorem tent_smooth : IsLocallySmoothAroundMax absDist tent :=
  ⟨point dyadic Node.root, fun x ↦ ⟨tent_le x, by
    simp only [tent, point_root, sub_self, abs_zero, absDist_apply]
    linarith⟩⟩

theorem tent_mem (x : Set.Ico (0 : ℝ) 1) : tent x ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := x.2.1
  have h1 := x.2.2
  have : |(x : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  exact ⟨by simp only [tent]; linarith,
    by simp only [tent]; linarith [abs_nonneg ((x : ℝ) - 1 / 2)]⟩

/-- `d = 0` and `C = 7` satisfy the `1/3`-near-optimality condition for the objective, up to every
`ε₀`. -/
theorem tent_nearOptimalityCondition (ε₀ : ℝ) :
    NearOptimalityCondition absDist tent (1 / 3) ε₀ 0 7 := by
  intro ε hε _ S hSopt hdisj
  have hsup : (⨆ y, tent y) = 1 := by
    rw [iSup_eq_of_isMaxOn (isMaxOn_univ_iff.2 tent_le)]
    simp [tent, point_root]
  have hmem : ∀ x ∈ S, 1 / 2 - ε ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 / 2 - ε + 2 * ε := by
    intro x hx
    have h := hSopt (mem_coe.2 hx)
    change (⨆ y, tent y) - ε ≤ tent x at h
    rw [hsup] at h
    simp only [tent] at h
    have := abs_le.1 (show |(x : ℝ) - 1 / 2| ≤ ε by linarith)
    constructor <;> linarith
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε / 3 ≤ |(x : ℝ) - y| := by
    intro x hx y hy hne
    by_contra hlt
    push Not at hlt
    have h1 : y ∈ absDist.ball x (1 / 3 * ε) := by
      rw [SemiMetric.mem_ball, absDist_apply]
      linarith
    have h2 : y ∈ absDist.ball y (1 / 3 * ε) := by
      rw [SemiMetric.mem_ball, absDist_apply, sub_self, abs_zero]
      positivity
    exact Set.disjoint_left.1 (hdisj (mem_coe.2 hx) (mem_coe.2 hy) hne) h1 h2
  have hc := card_le_of_mem_Icc (by positivity) (by positivity) hmem hsep
  have : 2 * ε / (ε / 3) = 6 := by
    field_simp
    ring
  rw [this] at hc
  simp only [neg_zero, Real.rpow_zero, mul_one]
  linarith

/-- The diameters `w(h) = 2^{-h-1}` decrease exponentially, with `c = 1/2` and `γ = 1/2`. -/
theorem halfLength_eq (h : ℕ) : halfLength h = 1 / 2 * (1 / 2) ^ h := by
  rw [one_div_pow, mul_one_div, eq_div_iff (by positivity), mul_comm]
  exact two_pow_mul_halfLength h

/-- `H = ⌊(9/8) ^ (1/2)⌋ = 1`. -/
theorem floor_rpow_nine_eighths : ⌊Real.rpow (((8 + 1 : ℕ) : ℝ) / (8 : ℕ)) (1 / 2)⌋₊ = 1 := by
  rw [Real.rpow_eq_pow, ← Real.sqrt_eq_rpow, Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  constructor
  · rw [Nat.cast_one]
    exact Real.one_le_sqrt.2 (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- The noise-free stacks `Z x u ω = f x` on the one-point probability space. -/
noncomputable def tentStacks (x : Set.Ico (0 : ℝ) 1) (_ : ℕ) (_ : Unit) : I :=
  ⟨tent x, tent_mem x⟩

open Classical in
/-- On the dyadic partition, for the objective `1 - |x - 1/2|` and noise-free stacks, with `k = 8`,
`n = 9`, `H = 1`, `m = 1` and `δ = 1/4`, the loss of the returned point is at most
`(2 + 2 · 2 ^ (1/2) / (1/2)) ε + (1/2) (1/2) ^ ((9/8) ^ (1/2) / 28 - 2)` with probability at
least `1/2`, and its expected loss is at most that bound plus `1/2`. -/
example :
    1 - 2 * (1 / 4) ≤ (Measure.dirac ()).real {_ω : Unit | loss tent (point dyadic
      ((TieRule.lex 2).argmax (expanded (state dyadic 8 1 (TieRule.lex 2)
        (bValue dyadic 8 (8 + 1) (1 / 4) (stackRewards dyadic 8 1 (8 + 1) (1 / 4) (TieRule.lex 2)
          fun x u ↦ tentStacks x u ())) (2 * 8 + 4)).tree)
        fun a ↦ mean dyadic (state dyadic 8 1 (TieRule.lex 2)
          (bValue dyadic 8 (8 + 1) (1 / 4) (stackRewards dyadic 8 1 (8 + 1) (1 / 4)
            (TieRule.lex 2) fun x u ↦ tentStacks x u ())) (2 * 8 + 4)).evals
          (stackRewards dyadic 8 1 (8 + 1) (1 / 4) (TieRule.lex 2) fun x u ↦ tentStacks x u ())
          (point dyadic a))) ≤
        (2 + 2 * Real.rpow ((2 : ℕ) * (1 : ℕ) * (1 : ℕ)) (1 / 2) / (1 / 2)) *
            eps 8 (8 + 1) (1 / 4) +
          1 / 2 * Real.rpow (1 / 2)
            (Real.rpow (((8 + 1 : ℕ) : ℝ) / (8 : ℕ)) (1 / 2) / (4 * 7) - 2)} ∧
    ∫ _ω, loss tent (point dyadic
      ((TieRule.lex 2).argmax (expanded (state dyadic 8 1 (TieRule.lex 2)
        (bValue dyadic 8 (8 + 1) (1 / 4) (stackRewards dyadic 8 1 (8 + 1) (1 / 4) (TieRule.lex 2)
          fun x u ↦ tentStacks x u ())) (2 * 8 + 4)).tree)
        fun a ↦ mean dyadic (state dyadic 8 1 (TieRule.lex 2)
          (bValue dyadic 8 (8 + 1) (1 / 4) (stackRewards dyadic 8 1 (8 + 1) (1 / 4)
            (TieRule.lex 2) fun x u ↦ tentStacks x u ())) (2 * 8 + 4)).evals
          (stackRewards dyadic 8 1 (8 + 1) (1 / 4) (TieRule.lex 2) fun x u ↦ tentStacks x u ())
          (point dyadic a))) ∂(Measure.dirac ()) ≤
        (2 + 2 * Real.rpow ((2 : ℕ) * (1 : ℕ) * (1 : ℕ)) (1 / 2) / (1 / 2)) *
            eps 8 (8 + 1) (1 / 4) +
          1 / 2 * Real.rpow (1 / 2)
            (Real.rpow (((8 + 1 : ℕ) : ℝ) / (8 : ℕ)) (1 / 2) / (4 * 7) - 2) +
          2 * (1 / 4) := by
  have hrun := fun _ : Unit ↦ isRun_succ dyadic (k := 8) (H := 1) (by norm_num) le_rfl
    (δ := 1 / 4) (by norm_num) (by norm_num) (TieRule.lex 2)
    (stackRewards dyadic 8 1 (8 + 1) (1 / 4) (TieRule.lex 2) fun x u ↦ tentStacks x u ())
    dyadic_point_child_ne
  have hy : ∀ _ω : Unit, ReadsStacks dyadic 8 1 (8 + 1) (1 / 4) (TieRule.lex 2)
      (fun x u ↦ tentStacks x u ())
      (stackRewards dyadic 8 1 (8 + 1) (1 / 4) (TieRule.lex 2) fun x u ↦ tentStacks x u ()) :=
    fun _ ↦ readsStacks_stackRewards _ _ _ _ _ _ _
  have hcond : NearOptimalityCondition absDist tent (1 / 3) (3 * halfLength 0) 0 7 :=
    tent_nearOptimalityCondition _
  refine ⟨measureReal_loss_le_of_eq_mul_pow (μ := Measure.dirac ()) dyadic tent_smooth
    dyadic_boundsDiameters (ν := 1) dyadic_wellShaped hcond halfLength_eq
    floor_rpow_nine_eighths.symm
    (fun x ↦ by
      convert (card_filter_le (nodesUpTo 2 (1 - 1)) fun a ↦ point dyadic a = x).trans
        (show (nodesUpTo 2 (1 - 1)).card ≤ 1 by decide))
    (by norm_num) (TieRule.lex 2) (Z := tentStacks)
    (fun _ _ _ _ ↦ measurable_const) (iIndepFun_const_unit _) (fun _ _ _ _ ↦ by simp [tentStacks])
    hy hrun, ?_⟩
  exact integral_loss_le_of_eq_mul_pow (μ := Measure.dirac ()) dyadic tent_smooth tent_mem
    dyadic_boundsDiameters (ν := 1) dyadic_wellShaped hcond halfLength_eq
    floor_rpow_nine_eighths.symm
    (fun x ↦ by
      convert (card_filter_le (nodesUpTo 2 (1 - 1)) fun a ↦ point dyadic a = x).trans
        (show (nodesUpTo 2 (1 - 1)).card ≤ 1 by decide))
    (by norm_num) (TieRule.lex 2) (Z := tentStacks)
    (fun _ _ _ _ ↦ measurable_const) (iIndepFun_const_unit _) (fun _ _ _ _ ↦ by simp [tentStacks])
    hy hrun

/-! ### The threshold of the choice of the parameters -/

/-- At `n = 2 ^ 30`, with `K = 2` and `m = 1`, the threshold `4 K m (log n) ^ (9/2) ≤ n` holds:
`log n = 30 log 2 < 21` and `8 · 21 ^ 5 ≤ 2 ^ 30`. -/
theorem threshold_two_pow_thirty :
    4 * (2 : ℕ) * (1 : ℕ) * Real.rpow (Real.log ((2 ^ 30 : ℕ) : ℝ)) (9 / 2) ≤
      ((2 ^ 30 : ℕ) : ℝ) := by
  have hlog : Real.log ((2 ^ 30 : ℕ) : ℝ) = 30 * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hL0 : 0 < Real.log ((2 ^ 30 : ℕ) : ℝ) := by
    rw [hlog]
    have := Real.log_two_gt_d9
    linarith
  have hL21 : Real.log ((2 ^ 30 : ℕ) : ℝ) ≤ 21 := by
    rw [hlog]
    have := Real.log_two_lt_d9
    linarith
  have h1 : Real.rpow (Real.log ((2 ^ 30 : ℕ) : ℝ)) (9 / 2) ≤ Real.rpow 21 (9 / 2) := by
    simp only [Real.rpow_eq_pow]
    exact Real.rpow_le_rpow hL0.le hL21 (by norm_num)
  have h2 : Real.rpow (21 : ℝ) (9 / 2) ≤ 21 ^ 5 := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  push_cast
  nlinarith

/-- At `n = 2 ^ 30`, with `K = 2` and `m = 1`, the choice `k = ⌈n / (log n) ^ 3⌉` and
`H = ⌊(n / k) ^ (1/2)⌋` gives `1 ≤ H` and `4 K H m ≤ k`, the hypotheses of the expected loss. -/
example {k H : ℕ} (hkdef : k = ⌈((2 ^ 30 : ℕ) : ℝ) / Real.log ((2 ^ 30 : ℕ) : ℝ) ^ 3⌉₊)
    (hHdef : H = ⌊Real.rpow (((2 ^ 30 : ℕ) : ℝ) / k) (1 / 2)⌋₊) :
    1 ≤ H ∧ 4 * 2 * H * 1 ≤ k :=
  let h := params_of_log (K := 2) (m := 1) (by norm_num) le_rfl (by norm_num)
    threshold_two_pow_thirty hkdef hHdef
  ⟨h.1, h.2.1⟩

end CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOOExpLoss
