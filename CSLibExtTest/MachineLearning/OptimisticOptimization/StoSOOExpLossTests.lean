/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.StoSOOExpLoss
import CSLibExt.MachineLearning.OptimisticOptimization.StoSOORuns
import CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOORunsTests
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
* At `n = 2 ^ 40`, with `k = ⌈n / (log n) ^ 3⌉`, `δ = n ^ (-1/2)` and `H = ⌊(n / k) ^ (1/2)⌋`,
  StoSOO has a run on the dyadic partition (`StoSOO.exists_isRun`), as the centers of the nodes are
  distinct and `H ≥ 15`; the expected-loss bound for this choice of the parameters holds on that
  run, for the objective `1 - |x - 1/2|`, noise-free stacks and every rule to break ties, and the
  bound is less than `1/2`, the largest loss of the objective.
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

/-! ### The expected loss on a run at `n = 2 ^ 40` -/

open CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOORuns in
/-- On the dyadic partition, distinct nodes have distinct centers: `(2 i + 1) / 2 ^ (h + 1)`
determines the depth `h`, by the parity of `(2 i + 1) 2 ^ d`, and then `i`. -/
theorem point_dyadic_injective : Function.Injective (point dyadic : Node 2 → _) := by
  have key : ∀ (h d : ℕ) (i : Fin (2 ^ h)) (j : Fin (2 ^ (h + d))),
      point dyadic ⟨h, i⟩ = point dyadic ⟨h + d, j⟩ → d = 0 ∧ (i : ℕ) = j := by
    intro h d i j hij
    have hr := congrArg Subtype.val hij
    rw [coe_point, coe_point, div_eq_div_iff (by positivity) (by positivity)] at hr
    have hn : (2 * (i : ℕ) + 1) * 2 ^ d * 2 ^ (h + 1) = (2 * (j : ℕ) + 1) * 2 ^ (h + 1) := by
      have : (2 * (i : ℕ) + 1) * 2 ^ (h + d + 1) = (2 * (j : ℕ) + 1) * 2 ^ (h + 1) := by
        exact_mod_cast hr
      rw [show h + d + 1 = d + (h + 1) by omega, pow_add, ← mul_assoc] at this
      exact this
    have hc := Nat.eq_of_mul_eq_mul_right (by positivity) hn
    rcases d with _ | e
    · simp only [pow_zero, mul_one] at hc
      exact ⟨rfl, by omega⟩
    · rw [pow_succ, ← mul_assoc] at hc
      generalize (2 * (i : ℕ) + 1) * 2 ^ e = t at hc
      omega
  rintro ⟨h, i⟩ ⟨h', j⟩ hij
  rcases le_total h h' with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨rfl, hv⟩ := key h d i j hij
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨rfl, hv⟩ := key h' d j i hij.symm
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hv.symm))

/-- On the dyadic partition, the `2 ^ H` nodes of depth `H` have distinct centers, so at least
`2 ^ H` centers have depth at most `H`. -/
theorem two_pow_le_card_centersUpTo (H : ℕ) : 2 ^ H ≤ (centersUpTo dyadic H).card := by
  classical
  have hinj : Function.Injective fun i : Fin (2 ^ H) ↦ point dyadic ⟨H, i⟩ :=
    fun i j hij ↦ eq_of_heq (Sigma.mk.inj_iff.1 (point_dyadic_injective hij)).2
  have hsub : (univ.image fun i : Fin (2 ^ H) ↦ point dyadic ⟨H, i⟩) ⊆ centersUpTo dyadic H := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact point_mem_centersUpTo le_rfl
  have := card_le_card hsub
  rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this

/-- On the dyadic partition, at most one node of a finite set has a given center, for every
decidability instance of the filter. -/
theorem card_filter_point_dyadic_le_one (s : Finset (Node 2)) (x : Set.Ico (0 : ℝ) 1)
    -- An implicit argument rather than an instance argument, so that it unifies with the
    -- classical instance of the statement where the lemma is used.
    {_ : DecidablePred fun a : Node 2 ↦ point dyadic a = x} :
    (s.filter fun a ↦ point dyadic a = x).card ≤ 1 :=
  card_le_one.2 fun _ ha _ hb ↦
    point_dyadic_injective ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)

/-- `27 < log (2 ^ 40) < 28`. -/
theorem log_two_pow_forty_mem :
    (27 : ℝ) < Real.log ((2 ^ 40 : ℕ) : ℝ) ∧ Real.log ((2 ^ 40 : ℕ) : ℝ) < 28 := by
  have hlog : Real.log ((2 ^ 40 : ℕ) : ℝ) = 40 * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  rw [hlog]
  constructor <;> linarith

/-- At `n = 2 ^ 40`, with `K = 2` and `m = 1`, the threshold `4 K m (log n) ^ (9/2) ≤ n` holds:
`log n < 28` and `8 · 28 ^ 5 ≤ 2 ^ 40`. -/
theorem threshold_two_pow_forty :
    4 * (2 : ℕ) * (1 : ℕ) * Real.rpow (Real.log ((2 ^ 40 : ℕ) : ℝ)) (9 / 2) ≤
      ((2 ^ 40 : ℕ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_two_pow_forty_mem
  have h1 : Real.rpow (Real.log ((2 ^ 40 : ℕ) : ℝ)) (9 / 2) ≤ Real.rpow 28 (9 / 2) := by
    simp only [Real.rpow_eq_pow]
    exact Real.rpow_le_rpow (by linarith) hhi.le (by norm_num)
  have h2 : Real.rpow (28 : ℝ) (9 / 2) ≤ 28 ^ 5 := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  push_cast
  nlinarith

/-- On the dyadic partition, with `K = 2` and `m = 1`, if `n ≥ 4`, `8 (log n) ^ (9/2) ≤ n` and
`27 < log n < 28`, the choice `k = ⌈n / (log n) ^ 3⌉` and `H = ⌊(n / k) ^ (1/2)⌋` satisfies the
conditions on the parameters of a run: `1 ≤ k`, `k + 1 ≤ n ≤ k |P_H|`. Indeed `H ≥ 15`, as
`(log n) ^ (3/2) / 2 ^ (1/2) ≤ (n / k) ^ (1/2)`, so that
`n ≤ k (log n) ^ 3 ≤ 21952 k ≤ 2 ^ H k ≤ k |P_H|`. -/
theorem admissible_of_log {n k H : ℕ} (hn4 : 4 ≤ n)
    (hnK : 4 * (2 : ℕ) * (1 : ℕ) * Real.rpow (Real.log n) (9 / 2) ≤ n)
    (hlo : (27 : ℝ) < Real.log n) (hhi : Real.log n < 28)
    (hkdef : k = ⌈(n : ℝ) / Real.log n ^ 3⌉₊)
    (hHdef : H = ⌊Real.rpow ((n : ℝ) / k) (1 / 2)⌋₊) :
    1 ≤ k ∧ k + 1 ≤ n ∧ n ≤ k * (centersUpTo dyadic H).card := by
  obtain ⟨hH1, hk, -, hka, -, -, hsq'⟩ :=
    params_of_log (K := 2) (m := 1) (by norm_num) le_rfl hn4 hnK hkdef hHdef
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hL3 : (8 : ℝ) ≤ Real.log n ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.log n by linarith) 3
    norm_num at this
    linarith
  -- `k + 1 ≤ n`, as `k < n / (log n) ^ 3 + 1 ≤ n / 8 + 1`.
  have hkn : k + 1 ≤ n := by
    have hlt : (k : ℝ) < n / Real.log n ^ 3 + 1 := by
      rw [hkdef]
      exact Nat.ceil_lt_add_one (by positivity)
    have hdiv : (n : ℝ) / Real.log n ^ 3 ≤ n / 8 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hL3
    have : (k : ℝ) + 1 ≤ n := by linarith
    exact_mod_cast this
  -- `H ≥ 15`.
  have hH15 : 15 ≤ H := by
    rw [hHdef]
    refine Nat.le_floor ?_
    have hLL : Real.log n ≤ Real.rpow (Real.log n) (3 / 2) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := Real.log n) (by linarith)
        (show (1 : ℝ) ≤ 3 / 2 by norm_num)
      rwa [Real.rpow_one] at this
    have hs2 : Real.rpow 2 (1 / 2) ≤ 142 / 100 := by
      rw [Real.rpow_eq_pow, ← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
      norm_num
    have hs0 : 0 < Real.rpow 2 (1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have : (15 : ℝ) ≤ Real.rpow (Real.log n) (3 / 2) / Real.rpow 2 (1 / 2) := by
      rw [le_div_iff₀ hs0]
      nlinarith
    push_cast
    linarith
  -- `n ≤ k |P_H|`.
  have hnk : n ≤ k * (centersUpTo dyadic H).card := by
    have h1 : (n : ℝ) ≤ k * Real.log n ^ 3 :=
      (div_le_iff₀ (show (0 : ℝ) < Real.log n ^ 3 by positivity)).1 hka
    have h2 : Real.log n ^ 3 ≤ 21952 := by
      have := pow_le_pow_left₀ (by linarith) hhi.le 3
      norm_num at this
      linarith
    have h3 : (21952 : ℕ) ≤ (centersUpTo dyadic H).card :=
      le_trans (by norm_num) ((Nat.pow_le_pow_right (by norm_num) hH15).trans
        (two_pow_le_card_centersUpTo H))
    have h3' : (21952 : ℝ) ≤ (centersUpTo dyadic H).card := by exact_mod_cast h3
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (n : ℝ) ≤ k * (centersUpTo dyadic H).card := by nlinarith
    exact_mod_cast this
  exact ⟨by omega, hkn, hnk⟩

/-- At `n = 2 ^ 40`, the bound of `integral_loss_le_of_eq_mul_pow_of_log` for this instance is less
than `1/2`, the largest loss of the objective. With `L = log n ∈ (27, 28)` and `n ^ (1/2) = 2 ^ 20`:
the first term is at most `1.12 (2 + 4 · 1.42 · 28) 28 ^ 2 / 2 ^ 20 ≤ 0.14`, the second at most
`1/4`, as its exponent `L ^ (3/2) / (28 · 2 ^ (1/2)) - 2` is at least `1` (`L ^ (3/2) ≥ 27 · 5`),
and the third at most `2 / 2 ^ 20`. -/
theorem bound_two_pow_forty_lt :
    Real.rpow (5 / 4) (1 / 2) * (2 + 2 * Real.rpow ((2 : ℕ) * (1 : ℕ)) (1 / 2) *
          Real.rpow (Real.log ((2 ^ 40 : ℕ) : ℝ)) (3 / 4) / (1 / 2)) *
          Real.log ((2 ^ 40 : ℕ) : ℝ) ^ 2 / Real.rpow ((2 ^ 40 : ℕ) : ℝ) (1 / 2) +
        1 / 2 * Real.rpow (1 / 2) (Real.rpow (Real.log ((2 ^ 40 : ℕ) : ℝ)) (3 / 2) /
          (4 * Real.rpow 2 (1 / 2) * 7) - 2) +
        2 / Real.rpow ((2 ^ 40 : ℕ) : ℝ) (1 / 2) < 1 / 2 := by
  obtain ⟨hlo, hhi⟩ := log_two_pow_forty_mem
  have hs : Real.rpow ((2 ^ 40 : ℕ) : ℝ) (1 / 2) = 2 ^ 20 := by
    rw [Real.rpow_eq_pow, ← Real.sqrt_eq_rpow, show ((2 ^ 40 : ℕ) : ℝ) = (2 ^ 20) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hs]
  generalize Real.log ((2 ^ 40 : ℕ) : ℝ) = L at hlo hhi ⊢
  simp only [Real.rpow_eq_pow]
  have ha : (5 / 4 : ℝ) ^ (1 / 2 : ℝ) ≤ 112 / 100 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
    norm_num
  have ha0 : 0 ≤ (5 / 4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hb : (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) ≤ 142 / 100 := by
    rw [show (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_le_left (by norm_num)]
    norm_num
  have hb0 : 0 ≤ (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  have hq : L ^ (3 / 4 : ℝ) ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le (x := L) (by linarith)
      (show (3 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hq0 : 0 ≤ L ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  -- The first term is at most `0.14`.
  have hA : (5 / 4 : ℝ) ^ (1 / 2 : ℝ) * (2 + 2 * (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
      L ^ (3 / 4 : ℝ) / (1 / 2)) * L ^ 2 / 2 ^ 20 ≤ 14 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have hbq : (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) * L ^ (3 / 4 : ℝ) ≤ 142 / 100 * 28 :=
      mul_le_mul hb (hq.trans hhi.le) hq0 (by norm_num)
    have h1 : 2 + 2 * (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) * L ^ (3 / 4 : ℝ) / (1 / 2) ≤
        2 + 4 * (142 / 100 * 28) := by
      linarith
    have h1' : 0 ≤ 2 + 2 * (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) * L ^ (3 / 4 : ℝ) /
        (1 / 2) := by positivity
    have h2 : L ^ 2 ≤ 28 ^ 2 := pow_le_pow_left₀ (by linarith) hhi.le 2
    have h3 := mul_le_mul (mul_le_mul ha h1 h1' (by norm_num)) h2 (by positivity) (by norm_num)
    nlinarith
  -- The second term is at most `1/4`.
  have hB : 1 / 2 * (1 / 2 : ℝ) ^ (L ^ (3 / 2 : ℝ) / (4 * (2 : ℝ) ^ (1 / 2 : ℝ) * 7) - 2) ≤
      1 / 4 := by
    have hs2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 142 / 100 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
      norm_num
    have hs0 : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hL32 : 27 * 5 ≤ L ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have h5 : (5 : ℝ) ≤ √L := Real.le_sqrt_of_sq_le (by linarith)
      nlinarith
    have he : (1 : ℝ) ≤ L ^ (3 / 2 : ℝ) / (4 * (2 : ℝ) ^ (1 / 2 : ℝ) * 7) - 2 := by
      have : (3 : ℝ) ≤ L ^ (3 / 2 : ℝ) / (4 * (2 : ℝ) ^ (1 / 2 : ℝ) * 7) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    have := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) he
    rw [Real.rpow_one] at this
    linarith
  have hT : (2 : ℝ) / 2 ^ 20 ≤ 1 / 100 := by norm_num
  linarith

open Classical in
/-- **The expected loss on a run of size `2 ^ 40`.** On the dyadic partition, for the objective
`1 - |x - 1/2|` and noise-free stacks, with `n = 2 ^ 40`, `k = ⌈n / (log n) ^ 3⌉`,
`δ = n ^ (-1/2)`, `H = ⌊(n / k) ^ (1/2)⌋`, `m = 1` and every rule to break ties, StoSOO has a run
(`StoSOO.exists_isRun`, with `admissible_of_log`), the expected loss of its returned point
satisfies the bound of `integral_loss_le_of_eq_mul_pow_of_log`, and this bound is less than `1/2`,
the largest loss of the objective (`bound_two_pow_forty_lt`). -/
example (τ : TieRule 2) {k H : ℕ} {δ : ℝ}
    (hkdef : k = ⌈((2 ^ 40 : ℕ) : ℝ) / Real.log ((2 ^ 40 : ℕ) : ℝ) ^ 3⌉₊)
    (hδdef : δ = Real.rpow ((2 ^ 40 : ℕ) : ℝ) (-1 / 2))
    (hHdef : H = ⌊Real.rpow (((2 ^ 40 : ℕ) : ℝ) / k) (1 / 2)⌋₊) :
    ∃ acts x, IsRun dyadic k H (2 ^ 40) δ τ
        (stackRewards dyadic k H (2 ^ 40) δ τ fun x u ↦ tentStacks x u ()) acts x ∧
      ∫ _ω, loss tent x ∂(Measure.dirac ()) ≤
        Real.rpow (5 / 4) (1 / 2) * (2 + 2 * Real.rpow ((2 : ℕ) * (1 : ℕ)) (1 / 2) *
            Real.rpow (Real.log ((2 ^ 40 : ℕ) : ℝ)) (3 / 4) / (1 / 2)) *
            Real.log ((2 ^ 40 : ℕ) : ℝ) ^ 2 / Real.rpow ((2 ^ 40 : ℕ) : ℝ) (1 / 2) +
          1 / 2 * Real.rpow (1 / 2) (Real.rpow (Real.log ((2 ^ 40 : ℕ) : ℝ)) (3 / 2) /
            (4 * Real.rpow 2 (1 / 2) * 7) - 2) +
          2 / Real.rpow ((2 ^ 40 : ℕ) : ℝ) (1 / 2) ∧
      Real.rpow (5 / 4) (1 / 2) * (2 + 2 * Real.rpow ((2 : ℕ) * (1 : ℕ)) (1 / 2) *
            Real.rpow (Real.log ((2 ^ 40 : ℕ) : ℝ)) (3 / 4) / (1 / 2)) *
            Real.log ((2 ^ 40 : ℕ) : ℝ) ^ 2 / Real.rpow ((2 ^ 40 : ℕ) : ℝ) (1 / 2) +
          1 / 2 * Real.rpow (1 / 2) (Real.rpow (Real.log ((2 ^ 40 : ℕ) : ℝ)) (3 / 2) /
            (4 * Real.rpow 2 (1 / 2) * 7) - 2) +
          2 / Real.rpow ((2 ^ 40 : ℕ) : ℝ) (1 / 2) < 1 / 2 := by
  have hn4 : 4 ≤ 2 ^ 40 := by norm_num
  obtain ⟨hk1, hkn, hnk⟩ := admissible_of_log hn4 threshold_two_pow_forty
    log_two_pow_forty_mem.1 log_two_pow_forty_mem.2 hkdef hHdef
  have hnr : (1 : ℝ) < ((2 ^ 40 : ℕ) : ℝ) := by norm_num
  have hδ0 : 0 < δ := hδdef ▸ Real.rpow_pos_of_pos (by linarith) _
  have hδ1 : δ < 1 := by
    rw [hδdef, Real.rpow_eq_pow]
    exact Real.rpow_lt_one_of_one_lt_of_neg hnr (by norm_num)
  obtain ⟨acts, x, hrun⟩ := exists_isRun τ
    (stackRewards dyadic k H (2 ^ 40) δ τ fun x u ↦ tentStacks x u ()) hk1 hkn hnk hδ0 hδ1
  refine ⟨acts, x, hrun, ?_, bound_two_pow_forty_lt⟩
  exact integral_loss_le_of_eq_mul_pow_of_log (μ := Measure.dirac ()) dyadic tent_smooth tent_mem
    dyadic_boundsDiameters (ν := 1) dyadic_wellShaped (tent_nearOptimalityCondition _)
    halfLength_eq hn4 threshold_two_pow_forty hkdef hδdef hHdef
    (fun y ↦ card_filter_point_dyadic_le_one _ y) τ (Z := tentStacks)
    (fun _ _ _ _ ↦ measurable_const) (iIndepFun_const_unit _) (fun _ _ _ _ ↦ by simp [tentStacks])
    (fun _ ↦ readsStacks_stackRewards _ _ _ _ _ _ _) (fun _ ↦ hrun)

end CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOOExpLoss
