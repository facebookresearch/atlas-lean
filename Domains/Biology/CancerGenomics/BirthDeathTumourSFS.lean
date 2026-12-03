/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Expected site frequency spectrum and mutational burden of a birth–death tumour

Cells of a tumour divide at per-capita rate `b ≥ 0` and die at per-capita rate `d ≥ 0` (a linear
birth–death process; time in the units of the rates). At each division both daughter cells
receive independent `Poisson(m)` numbers of new mutations, and every mutation is new (infinite
sites). Over an interval `[0, t]` that starts with `N₀ ≥ 1` cells, Stein and Werner express the
expected site frequency spectrum (`S_k`, the number of mutations carried by exactly `k` cells at
time `t`) and the expected total mutational burden (`B = ∑_k S_k`) through two quantities of the
cell population alone:

* `p(x → y, t)`, the probability that the population has `y` cells at time `t` when it has `x`
  at time `0` (`MathlibExt.Probability.LinearBirthDeath.transitionProb`), with
  `p(x → 0, t) = α(t)^x`, `α(t) = d (e^{(b-d)t} - 1) / (b e^{(b-d)t} - d)` for `b ≠ d` and
  `α(t) = b t / (1 + b t)` for `b = d` (Eq. (1));
* `N(t') = N₀ e^{(b-d)t'}`, the expected population size at time `t'` (`expectedSize`).

Theorems 1 and 2 of the source read, conditioned on survival to time `t`,

* `E[S_k^{(new)}] = (1 - p(N₀ → 0, t))⁻¹ ∫_0^t 2 m b N(t') p(1 → k, t - t') dt'` (`sfsNew`),
* `E[S_k^{(pre)}] = (1 - p(N₀ → 0, t))⁻¹ ∑_{k'=1}^{N₀} E[S_{k'}^{(init)}] p(k' → k, t)`
  (`sfsPre`),
* `E[B^{(new)}] = (1 - p(N₀ → 0, t))⁻¹ ∫_0^t 2 m b N(t') (1 - p(1 → 0, t - t')) dt'`
  (`burdenNew`),
* `E[B^{(pre)}] = (1 - p(N₀ → 0, t))⁻¹ ∑_{k'=1}^{N₀} E[S_{k'}^{(init)}] (1 - p(k' → 0, t))`
  (`burdenPre`),

for mutations newly arising in `[0, t]` and for mutations already present at time `0`, whose
expected spectrum at time `0` is `E[S_{k'}^{(init)}]`. The right-hand sides are defined here,
with the facts about them that need no cell tree: Theorem 2 is Theorem 1 summed over `k ≥ 1`,
and the burden integral has the closed forms of Eqs. (19) and (21). The random spectrum and
burden of the cell tree are those of `Domains.Biology.CancerGenomics.BirthDeathTumourTree`.

## Main definitions

* `expectedSize N₀ b d t`: `N(t) = N₀ e^{(b-d)t}`; `conditionedSize N₀ b d t`: the expected size
  given survival, `N₀ e^{(b-d)t} / (1 - p(N₀ → 0, t))` (Eq. (2)).
* `sfsNew`, `sfsPre`, `burdenNew`, `burdenPre`: the right-hand sides of Theorems 1 and 2.

## Main results

* `hasSum_mul_transitionProb_expectedSize`, `hasSum_mul_transitionProb_div`: `N(t)` and `Ñ(t)`
  are the means of `p(N₀ → ·, t)` and of `p(N₀ → ·, t)` given a positive size.
* `hasSum_sfsNew`, `hasSum_sfsPre`: summing the spectrum of Theorem 1 over `k ≥ 1` gives the
  burden of Theorem 2, for new and for preexisting mutations.
* `integral_burden_balanced`, `burdenNew_balanced`, `burdenNew_balanced_eq_conditionedSize`,
  `tendsto_burdenNew_balanced_div`: for balanced rates `b = d` the burden integral is
  `2 m N₀ ln(1 + b t)`, the conditioned burden is `2 m Ñ(t) ln(1 + b t)` (Eq. (21), with
  `N_f = Ñ(t_f)` the expected size given survival), and the conditioned burden per initial cell
  tends to `2 m ln(1 + b t)` as `N₀ → ∞`.
* `integral_burden_of_ne`, `burdenNew_one_of_ne`, `tendsto_burdenNew_one_div`: for `b ≠ d` and
  `d > 0` the burden integral in closed form, Eq. (19) for a population started from one cell,
  and its limit `2 m (b / d) ln(b / (b - d))` per cell for `d < b` as `t → ∞`.

## Conventions

The definitions are total: for `N₀ = 0` the conditioning factor `1 / (1 - p(0 → 0, t))` is
`1 / 0 = 0`. The statements assume `0 ≤ b`, `0 ≤ d` and `0 ≤ t`, which make `p(x → ·, t)` a
probability law and `p(N₀ → 0, t) < 1` for `N₀ ≥ 1`.

## References

* A. Stein and B. Werner, *On the patterns of genetic intra-tumor heterogeneity before and after
  treatment*, Genetics 230 (2025), iyaf101, <https://doi.org/10.1093/genetics/iyaf101>,
  PMCID PMC12341898: Eqs. (1), (2), (7), (8), (17)–(19), (21), Theorems 1 and 2.
* D. G. Kendall, *On the generalized "birth-and-death" process*, Ann. Math. Statist. 19 (1948),
  1–15.
* N. T. J. Bailey, *The Elements of Stochastic Processes with Applications to the Natural
  Sciences*, Wiley (1964), ch. 8.
-/

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped Interval
open MathlibExt.Probability.LinearBirthDeath

namespace Domains.Biology.CancerGenomics.BirthDeathTumourSFS

variable {b d t : ℝ}

/-! ### Expected sizes -/

/-- **The expected population size.** `N(t) = N₀ e^{(b-d)t}`, which for `0 ≤ b`, `0 ≤ d`, `0 ≤ t`
is the expected size at time `t` of a linear birth–death population with per-capita birth rate
`b`, death rate `d` and `N₀` individuals at time `0` (`hasSum_mul_transitionProb_expectedSize`).

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, after Eq. (2) and
Theorem 1 (`N(t')`). -/
noncomputable def expectedSize (N₀ : ℕ) (b d t : ℝ) : ℝ := N₀ * exp ((b - d) * t)

/-- **The expected size is the mean of the transition law:**
`∑_y y p(N₀ → y, t) = N(t) = N₀ e^{(b-d)t}` for `0 ≤ b`, `0 ≤ d`, `0 ≤ t`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, after Eq. (2)
(`N(t) = a e^{(b-d)t}`); D. G. Kendall (1948). -/
theorem hasSum_mul_transitionProb_expectedSize (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) (N₀ : ℕ) :
    HasSum (fun y : ℕ ↦ (y : ℝ) * transitionProb b d t N₀ y) (expectedSize N₀ b d t) :=
  hasSum_mul_transitionProb hb hd ht N₀

/-- **The expected size given survival (Eq. (2)).** `Ñ(t) = N₀ e^{(b-d)t} / (1 - p(N₀ → 0, t))`,
which for `0 ≤ b`, `0 ≤ d`, `0 ≤ t` is the expected size at time `t` of a linear birth–death
population started from `N₀` individuals, conditioned on survival to time `t`
(`hasSum_mul_transitionProb_div`). It is `0` for `N₀ = 0`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eq. (2). -/
noncomputable def conditionedSize (N₀ : ℕ) (b d t : ℝ) : ℝ :=
  expectedSize N₀ b d t / (1 - transitionProb b d t N₀ 0)

/-- **The conditioned size is the mean size given survival:** for `0 ≤ b`, `0 ≤ d`, `0 ≤ t`,
`∑_{y ≥ 1} y p(N₀ → y, t) / (1 - p(N₀ → 0, t)) = Ñ(t)`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eq. (2). -/
theorem hasSum_mul_transitionProb_div (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) (N₀ : ℕ) :
    HasSum (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) * transitionProb b d t N₀ (y + 1) /
      (1 - transitionProb b d t N₀ 0)) (conditionedSize N₀ b d t) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_mul_transitionProb_expectedSize hb hd ht N₀)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at h
  exact h.div_const _

/-! ### Theorems 1 and 2: the right-hand sides -/

/-- **Theorem 1, newly arising mutations (Eq. (7)): the right-hand side.** For per-capita birth
rate `b`, death rate `d`, mean `m` of the `Poisson(m)` numbers of new mutations of each daughter
cell, `N₀` cells at time `0` and `N(t') = N₀ e^{(b-d)t'}`,
`sfsNew m b d N₀ t k = (1 - p(N₀ → 0, t))⁻¹ ∫_0^t 2 m b N(t') p(1 → k, t - t') dt'`.
By the source's Theorem 1, for `0 ≤ b`, `0 ≤ d`, `0 ≤ t`, `N₀ ≥ 1` and `k ≥ 1` this is the
expected number of mutations that arise during `[0, t]` and are carried by exactly `k` cells at
time `t`, conditioned on survival to time `t`: divisions happen at rate `b N(t')`, each gives
`2 m` new mutations on average, and a mutation that arises at time `t'` on one cell is carried by
`k` cells at time `t` when that cell's family has `k` cells after time `t - t'`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 1, Eq. (7). -/
noncomputable def sfsNew (m b d : ℝ) (N₀ : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  1 / (1 - transitionProb b d t N₀ 0) *
    ∫ s in (0)..t, 2 * m * b * expectedSize N₀ b d s * transitionProb b d (t - s) 1 k

/-- **Theorem 1, preexisting mutations (Eq. (8)): the right-hand side.** For per-capita rates `b`,
`d`, `N₀` cells at time `0` and `sfsInit k'` mutations carried by exactly `k'` of them,
`sfsPre b d N₀ t sfsInit k = (1 - p(N₀ → 0, t))⁻¹ ∑_{k'=1}^{N₀} sfsInit k' p(k' → k, t)`.
By the source's Theorem 1, for `0 ≤ b`, `0 ≤ d`, `0 ≤ t`, `N₀ ≥ 1` and `k ≥ 1` this is the
expected number of those mutations carried by exactly `k` cells at time `t`, conditioned on
survival to time `t`, when `sfsInit` is the expected initial spectrum: the carriers of a mutation
form a subpopulation that grows from `k'` cells as an independent linear birth–death process.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 1, Eq. (8). -/
noncomputable def sfsPre (b d : ℝ) (N₀ : ℕ) (t : ℝ) (sfsInit : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 / (1 - transitionProb b d t N₀ 0) *
    ∑ k' ∈ Finset.Icc 1 N₀, sfsInit k' * transitionProb b d t k' k

/-- **Theorem 2, newly arising mutations (Eq. (17)): the right-hand side.** For per-capita rates
`b`, `d`, mutation mean `m`, `N₀` cells at time `0` and `N(t') = N₀ e^{(b-d)t'}`,
`burdenNew m b d N₀ t = (1 - p(N₀ → 0, t))⁻¹ ∫_0^t 2 m b N(t') (1 - p(1 → 0, t - t')) dt'`.
By the source's Theorem 2, for `0 ≤ b`, `0 ≤ d`, `0 ≤ t` and `N₀ ≥ 1` this is the expected
number of mutations that arise during `[0, t]` and are still carried by at least one cell at
time `t` (the total mutational burden of new mutations), conditioned on survival to time `t`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 2, Eq. (17). -/
noncomputable def burdenNew (m b d : ℝ) (N₀ : ℕ) (t : ℝ) : ℝ :=
  1 / (1 - transitionProb b d t N₀ 0) *
    ∫ s in (0)..t, 2 * m * b * expectedSize N₀ b d s * (1 - transitionProb b d (t - s) 1 0)

/-- **Theorem 2, preexisting mutations (Eq. (18)): the right-hand side.** For per-capita rates `b`,
`d`, `N₀` cells at time `0` and `sfsInit k'` mutations carried by exactly `k'` of them,
`burdenPre b d N₀ t sfsInit = (1 - p(N₀ → 0, t))⁻¹ ∑_{k'=1}^{N₀} sfsInit k' (1 - p(k' → 0, t))`.
By the source's Theorem 2, for `0 ≤ b`, `0 ≤ d`, `0 ≤ t` and `N₀ ≥ 1` this is the expected number
of those mutations still carried by at least one cell at time `t`, conditioned on survival to
time `t`, when `sfsInit` is the expected initial spectrum.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 2, Eq. (18). -/
noncomputable def burdenPre (b d : ℝ) (N₀ : ℕ) (t : ℝ) (sfsInit : ℕ → ℝ) : ℝ :=
  1 / (1 - transitionProb b d t N₀ 0) *
    ∑ k' ∈ Finset.Icc 1 N₀, sfsInit k' * (1 - transitionProb b d t k' 0)

/-- Kendall's probabilities are continuous in time on `[0, ∞)`. -/
private lemma continuousAt_prob (hb : 0 ≤ b) (hd : 0 ≤ d) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    ContinuousAt (fun u ↦ prob b d u n) u := by
  rcases n with _ | n
  · exact (hasDerivAt_prob_zero hb hd hu).continuousAt
  · exact (hasDerivAt_prob_succ hb hd hu n).continuousAt

/-- `s ↦ c(s) p(1 → n, t - s)` is continuous on `[0, t]` for continuous `c`. -/
private lemma continuousOn_mul_transitionProb (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t)
    {c : ℝ → ℝ} (hc : Continuous c) (n : ℕ) :
    ContinuousOn (fun s ↦ c s * transitionProb b d (t - s) 1 n) (uIcc 0 t) := by
  simp only [transitionProb_one_left]
  intro s hs
  rw [uIcc_of_le ht] at hs
  have hts : 0 ≤ t - s := by linarith [hs.2]
  exact (hc.continuousAt.mul ((continuousAt_prob hb hd hts n).comp
    (by fun_prop : ContinuousAt (fun s : ℝ ↦ t - s) s))).continuousWithinAt

/-- **Theorem 2 is Theorem 1 summed over `k ≥ 1`, for new mutations.** For `0 ≤ b`, `0 ≤ d`,
`0 ≤ t`, every `m` and `N₀`,
`∑_{k ≥ 1} (1 - p(N₀ → 0, t))⁻¹ ∫_0^t 2 m b N(t') p(1 → k, t - t') dt'
  = (1 - p(N₀ → 0, t))⁻¹ ∫_0^t 2 m b N(t') (1 - p(1 → 0, t - t')) dt'`,
since `∑_{k ≥ 1} p(1 → k, s) = 1 - p(1 → 0, s)`: the series converges and the sum and the
integral may be exchanged.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, after Theorem 2
(`E[B] = ∑_k E[S_k]`). -/
theorem hasSum_sfsNew (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) (m : ℝ) (N₀ : ℕ) :
    HasSum (fun k : ℕ ↦ sfsNew m b d N₀ t (k + 1)) (burdenNew m b d N₀ t) := by
  unfold sfsNew burdenNew
  refine HasSum.mul_left _ ?_
  have hc : Continuous fun s ↦ 2 * m * b * expectedSize N₀ b d s := by
    unfold expectedSize
    fun_prop
  have hmem : ∀ s ∈ Ι (0 : ℝ) t, 0 ≤ t - s := fun s hs ↦ by
    rw [uIoc_of_le ht] at hs
    linarith [hs.2]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n s ↦ |2 * m * b * expectedSize N₀ b d s| * transitionProb b d (t - s) 1 (n + 1))
    (fun n ↦ ((continuousOn_mul_transitionProb hb hd ht hc (n + 1)).mono
      uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (fun n ↦ Eventually.of_forall fun s hs ↦ ?_)
    (Eventually.of_forall fun s hs ↦
      ((hasSum_transitionProb_succ hb hd (hmem s hs) 1).mul_left _).summable) ?_
    (Eventually.of_forall fun s hs ↦
      (hasSum_transitionProb_succ hb hd (hmem s hs) 1).mul_left _)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (transitionProb_nonneg hb hd (hmem s hs) 1 (n + 1))]
  · have hg : IntervalIntegrable
        (fun s ↦ |2 * m * b * expectedSize N₀ b d s| * (1 - transitionProb b d (t - s) 1 0))
        volume 0 t := by
      have h := continuousOn_mul_transitionProb hb hd ht hc.abs 0
      have h' : ContinuousOn (fun s ↦ |2 * m * b * expectedSize N₀ b d s|) (uIcc 0 t) :=
        hc.abs.continuousOn
      exact (h'.sub h).intervalIntegrable.congr (fun s _ ↦ by simp only [Pi.sub_apply]; ring)
    refine IntervalIntegrable.congr (fun s hs ↦ ?_) hg
    exact (((hasSum_transitionProb_succ hb hd (hmem s hs) 1).mul_left _).tsum_eq).symm

/-- **Theorem 2 is Theorem 1 summed over `k ≥ 1`, for preexisting mutations.** For `0 ≤ b`,
`0 ≤ d`, `0 ≤ t` and every initial spectrum `sfsInit`,
`∑_{k ≥ 1} (1 - p(N₀ → 0, t))⁻¹ ∑_{k'=1}^{N₀} sfsInit k' p(k' → k, t)
  = (1 - p(N₀ → 0, t))⁻¹ ∑_{k'=1}^{N₀} sfsInit k' (1 - p(k' → 0, t))`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, after Theorem 2
(`E[B] = ∑_k E[S_k]`). -/
theorem hasSum_sfsPre (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) (N₀ : ℕ) (sfsInit : ℕ → ℝ) :
    HasSum (fun k : ℕ ↦ sfsPre b d N₀ t sfsInit (k + 1)) (burdenPre b d N₀ t sfsInit) := by
  unfold sfsPre burdenPre
  exact (hasSum_sum fun k' _ ↦ (hasSum_transitionProb_succ hb hd ht k').mul_left
    (sfsInit k')).mul_left _

/-! ### The burden of new mutations in closed form -/

/-- **The burden integral for balanced rates.** When the birth and death rates are equal,
`b = d ≥ 0`, the expected size stays `N(t') = N₀` and `p(1 → 0, u) = b u / (1 + b u)`, so for
`t ≥ 0`
`∫_0^t 2 m b N(t') (1 - p(1 → 0, t - t')) dt' = 2 m N₀ ln(1 + b t)`.
This is the expected burden of mutations newly arising during `[0, t]`, before conditioning on
survival; dividing by the survival probability gives Eq. (21)
(`burdenNew_balanced_eq_conditionedSize`).

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 2 (Eq. (17))
and Eq. (21). -/
theorem integral_burden_balanced (m : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (N₀ : ℕ) :
    ∫ s in (0)..t, 2 * m * b * expectedSize N₀ b b s * (1 - transitionProb b b (t - s) 1 0) =
      2 * m * N₀ * log (1 + b * t) := by
  have hpos : ∀ s ∈ uIcc 0 t, 0 < 1 + b * (t - s) := fun s hs ↦ by
    rw [uIcc_of_le ht] at hs
    nlinarith [hs.2]
  have heq : EqOn
      (fun s ↦ 2 * m * b * expectedSize N₀ b b s * (1 - transitionProb b b (t - s) 1 0))
      (fun s ↦ 2 * m * N₀ * (b / (1 + b * (t - s)))) (uIcc 0 t) := by
    intro s hs
    have h1 := (hpos s hs).ne'
    simp only [expectedSize, sub_self, zero_mul, exp_zero, mul_one, transitionProb_one_zero,
      extinctionProb, ↓reduceIte]
    field_simp
    ring
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s ↦ -(2 * m * N₀) * log (1 + b * (t - s)))
      (2 * m * N₀ * (b / (1 + b * (t - s)))) s := by
    intro s hs
    have h1 := (hpos s hs).ne'
    have hin : HasDerivAt (fun s ↦ 1 + b * (t - s)) (b * -1) s :=
      (((hasDerivAt_id s).const_sub t).const_mul b).const_add 1
    convert (hin.log h1).const_mul (-(2 * m * N₀)) using 1
    field_simp
  have hint : IntervalIntegrable (fun s ↦ 2 * m * N₀ * (b / (1 + b * (t - s)))) volume 0 t :=
    (continuousOn_const.mul (continuousOn_const.div (by fun_prop)
      fun s hs ↦ (hpos s hs).ne')).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- **The conditioned burden for balanced rates.** For `b = d ≥ 0` and `t ≥ 0`, the
right-hand side of Theorem 2 for new mutations is
`(1 - (b t / (1 + b t))^{N₀})⁻¹ · 2 m N₀ ln(1 + b t)`, the burden integral divided by the
survival probability `1 - p(N₀ → 0, t)`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eqs. (1), (17) and
(21). -/
theorem burdenNew_balanced (m : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (N₀ : ℕ) :
    burdenNew m b b N₀ t =
      1 / (1 - (b * t / (1 + b * t)) ^ N₀) * (2 * m * N₀ * log (1 + b * t)) := by
  rw [burdenNew, integral_burden_balanced m hb ht, transitionProb_zero_right]
  simp [extinctionProb]

/-- **The burden of new mutations under balanced rates (Eq. (21)).** For `b = d ≥ 0` and `t ≥ 0`,
the right-hand side of Theorem 2 for new mutations is `2 m Ñ(t) ln(1 + b t)`, where
`Ñ(t) = N₀ / (1 - (b t / (1 + b t))^{N₀})` is the expected size at time `t` given survival
(`conditionedSize`). With the source's `N_f = Ñ(t_f)`, the expected size after a treatment of
length `t_f` conditioned on survival, this is Eq. (21), `E[B^{(new)}] = 2 m N_f ln(1 + b₂ t_f)`,
exactly.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eqs. (17) and (21),
with `N_f = Ñ(t_f)` as defined after Eq. (12). -/
theorem burdenNew_balanced_eq_conditionedSize (m : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (N₀ : ℕ) :
    burdenNew m b b N₀ t = 2 * m * conditionedSize N₀ b b t * log (1 + b * t) := by
  rw [burdenNew_balanced m hb ht, conditionedSize, expectedSize, transitionProb_zero_right]
  simp only [extinctionProb, ↓reduceIte, sub_self, zero_mul, exp_zero, mul_one]
  ring

/-- **The large-population form of Eq. (21).** For `b = d ≥ 0` and `t ≥ 0`, the conditioned
burden of new mutations per initial cell tends to `2 m ln(1 + b t)` as the initial (and
unconditioned expected) population size `N₀` tends to infinity:
`burdenNew m b b N₀ t / N₀ → 2 m ln(1 + b t)`. So for many cells conditioning on survival is
negligible, and `N_f` in Eq. (21) may be read as the unconditioned size `N₀`, the reading for
large `N_f` that the roadmap entry for this result gives; Eq. (21) itself holds exactly with
`N_f = Ñ(t_f)` (`burdenNew_balanced_eq_conditionedSize`).

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eq. (21). -/
theorem tendsto_burdenNew_balanced_div (m : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    Tendsto (fun N₀ : ℕ ↦ burdenNew m b b N₀ t / N₀) atTop (𝓝 (2 * m * log (1 + b * t))) := by
  set q := b * t / (1 + b * t) with hq
  have h1 : 0 < 1 + b * t := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one h1).2 (by linarith)
  have hpow : Tendsto (fun N : ℕ ↦ q ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have key : Tendsto (fun N : ℕ ↦ 2 * m * log (1 + b * t) / (1 - q ^ N)) atTop
      (𝓝 (2 * m * log (1 + b * t) / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub hpow) (by norm_num)
  rw [sub_zero, div_one] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hN)
  have hqN : 1 - q ^ N ≠ 0 := (sub_pos.2 (pow_lt_one₀ hq0 hq1 (by omega))).ne'
  rw [burdenNew_balanced m hb ht, ← hq]
  field_simp

/-- **The burden integral for unequal rates.** For `0 ≤ b`, `0 < d`, `b ≠ d` and `t ≥ 0`,
`∫_0^t 2 m b N(t') (1 - p(1 → 0, t - t')) dt'
  = 2 m (b / d) N(t) ln(b / (b - d) - e^{-(b-d)t} d / (b - d))` with `N(t) = N₀ e^{(b-d)t}`:
the expected burden of mutations newly arising during `[0, t]`, before conditioning on survival.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 2 and
Eq. (19). -/
theorem integral_burden_of_ne (m : ℝ) (hb : 0 ≤ b) (hd : 0 < d) (hbd : b ≠ d) (ht : 0 ≤ t)
    (N₀ : ℕ) :
    ∫ s in (0)..t, 2 * m * b * expectedSize N₀ b d s * (1 - transitionProb b d (t - s) 1 0) =
      2 * m * (b / d) * expectedSize N₀ b d t *
        log (b / (b - d) - exp (-((b - d) * t)) * (d / (b - d))) := by
  have hr0 : b - d ≠ 0 := sub_ne_zero.2 hbd
  have hts : ∀ s ∈ uIcc 0 t, 0 ≤ t - s := fun s hs ↦ by
    rw [uIcc_of_le ht] at hs
    linarith [hs.2]
  have heq : EqOn
      (fun s ↦ 2 * m * b * expectedSize N₀ b d s * (1 - transitionProb b d (t - s) 1 0))
      (fun s ↦ 2 * m * b * N₀ * (b - d) * exp ((b - d) * t) /
        (b * exp ((b - d) * (t - s)) - d)) (uIcc 0 t) := by
    intro s hs
    have hD := denom_ne hb (hts s hs) hbd
    simp only [expectedSize, transitionProb_one_zero]
    rw [one_sub_extinctionProb_of_ne hb (hts s hs) hbd,
      show (b - d) * t = (b - d) * s + (b - d) * (t - s) by ring, exp_add]
    field_simp
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt
      (fun s ↦ -(2 * m * b * N₀ * exp ((b - d) * t) / d) *
        (log (b * exp ((b - d) * (t - s)) - d) - (b - d) * (t - s)))
      (2 * m * b * N₀ * (b - d) * exp ((b - d) * t) / (b * exp ((b - d) * (t - s)) - d)) s := by
    intro s hs
    have hD := denom_ne hb (hts s hs) hbd
    have hlin : HasDerivAt (fun s ↦ (b - d) * (t - s)) ((b - d) * -1) s :=
      ((hasDerivAt_id s).const_sub t).const_mul (b - d)
    have hexp : HasDerivAt (fun s ↦ b * exp ((b - d) * (t - s)) - d)
        (b * (exp ((b - d) * (t - s)) * ((b - d) * -1))) s :=
      (hlin.exp.const_mul b).sub_const d
    convert ((hexp.log hD).sub hlin).const_mul (-(2 * m * b * N₀ * exp ((b - d) * t) / d))
      using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun s ↦ 2 * m * b * N₀ * (b - d) * exp ((b - d) * t) /
      (b * exp ((b - d) * (t - s)) - d)) volume 0 t :=
    (continuousOn_const.div (by fun_prop) fun s hs ↦
      denom_ne hb (hts s hs) hbd).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hE := exp_pos ((b - d) * t)
  have hDt := denom_ne hb ht hbd
  have hlog : log (b / (b - d) - exp (-((b - d) * t)) * (d / (b - d))) =
      log (b * exp ((b - d) * t) - d) - (b - d) * t - log (b - d) := by
    rw [show b / (b - d) - exp (-((b - d) * t)) * (d / (b - d)) =
        (b * exp ((b - d) * t) - d) * exp (-((b - d) * t)) / (b - d) by
      rw [exp_neg]
      field_simp]
    rw [log_div (mul_ne_zero hDt (exp_pos _).ne') hr0, log_mul hDt (exp_pos _).ne', log_exp]
    ring
  rw [hlog]
  simp only [expectedSize, sub_self, sub_zero, mul_zero, exp_zero, mul_one]
  field_simp
  ring

/-- **The burden of new mutations from one cell (Eq. (19)).** For a population started from one
cell (`N₀ = 1`), with `0 ≤ b`, `0 < d`, `b ≠ d` and `t ≥ 0`, let
`N_d = Ñ(t) = e^{(b-d)t} / (1 - α(t))` be the expected size at time `t` given survival and
`α(t) = p(1 → 0, t)`. The right-hand side of Theorem 2 for new mutations is
`2 m N_d (b / d) ln(b / (b - d) - N_d⁻¹ / (1 - α(t)) · d / (b - d))`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eq. (19). -/
theorem burdenNew_one_of_ne (m : ℝ) (hb : 0 ≤ b) (hd : 0 < d) (hbd : b ≠ d) (ht : 0 ≤ t) :
    burdenNew m b d 1 t = 2 * m * conditionedSize 1 b d t * (b / d) *
      log (b / (b - d) - (conditionedSize 1 b d t)⁻¹ / (1 - extinctionProb b d t) *
        (d / (b - d))) := by
  have hα := (extinctionProb_mem_Ico hb hd.le ht).2
  have hα' : 1 - extinctionProb b d t ≠ 0 := (sub_pos.2 hα).ne'
  have hE := exp_pos ((b - d) * t)
  have hN : (conditionedSize 1 b d t)⁻¹ / (1 - extinctionProb b d t) = exp (-((b - d) * t)) := by
    simp only [conditionedSize, expectedSize, transitionProb_zero_right, pow_one, Nat.cast_one,
      one_mul, exp_neg]
    field_simp
  rw [hN, burdenNew, integral_burden_of_ne m hb hd hbd ht]
  simp only [conditionedSize, expectedSize, transitionProb_zero_right, pow_one, Nat.cast_one]
  field_simp

/-- **The burden at detection for a large tumour (Eq. (19), second line).** For a population
started from one cell with `0 < d < b`, the conditioned burden of new mutations per cell of the
conditioned expected size `N_d = Ñ(t)` tends to `2 m (b / d) ln(b / (b - d))` as `t → ∞`
(equivalently, as `N_d → ∞`).

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eq. (19). -/
theorem tendsto_burdenNew_one_div (m : ℝ) (hd : 0 < d) (hdb : d < b) :
    Tendsto (fun t ↦ burdenNew m b d 1 t / conditionedSize 1 b d t) atTop
      (𝓝 (2 * m * (b / d) * log (b / (b - d)))) := by
  have hb : 0 ≤ b := hd.le.trans hdb.le
  have hr : 0 < b - d := sub_pos.2 hdb
  have he : Tendsto (fun t ↦ exp (-((b - d) * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  have hpos : 0 < b / (b - d) := div_pos (hd.trans hdb) hr
  have key : Tendsto (fun t ↦ 2 * m * (b / d) *
      log (b / (b - d) - exp (-((b - d) * t)) * (d / (b - d)))) atTop
      (𝓝 (2 * m * (b / d) * log (b / (b - d) - 0 * (d / (b - d))))) :=
    ((continuousAt_log (by simpa using hpos.ne')).tendsto.comp
      (tendsto_const_nhds.sub (he.mul_const _))).const_mul _
  rw [zero_mul, sub_zero] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hα := (extinctionProb_mem_Ico hb hd.le ht).2
  have hα' : 1 - extinctionProb b d t ≠ 0 := (sub_pos.2 hα).ne'
  have hNd : conditionedSize 1 b d t ≠ 0 := by
    simp only [conditionedSize, expectedSize, transitionProb_zero_right, pow_one, Nat.cast_one,
      one_mul]
    exact div_ne_zero (exp_pos _).ne' hα'
  have hN : (conditionedSize 1 b d t)⁻¹ / (1 - extinctionProb b d t) = exp (-((b - d) * t)) := by
    simp only [conditionedSize, expectedSize, transitionProb_zero_right, pow_one, Nat.cast_one,
      one_mul, exp_neg]
    field_simp
  rw [burdenNew_one_of_ne m hb hd hdb.ne' ht, hN]
  field_simp

end Domains.Biology.CancerGenomics.BirthDeathTumourSFS
