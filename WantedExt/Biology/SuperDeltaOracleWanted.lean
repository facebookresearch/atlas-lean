/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Set.Basic

/-!
# Super-delta pairwise t-statistics and the oracle statistic

For genes `i`, samples `j` and groups `a ∈ {A, B}` of sizes `N_A, N_B`,
log-expression is `y^a_{ij} = μ^a_i + α^a_j + ε^a_{ij}` with a per-sample random
effect `α^a_j` shared by all genes and `ε^a_{ij} ~ N(0, σ²)` i.i.d. The oracle
expression is `x^a_{ij} = μ^a_i + ε^a_{ij}`, and `H₀(i)` is `d_i = μ^A_i - μ^B_i = 0`.

For each pair `i ≠ i'`, the differences
`δ^a_{ii',j} = y^a_{ij} - y^a_{i'j} = x^a_{ij} - x^a_{i'j}` are free of `α^a_j`
with variance `2σ²`. Let `t_{ii'}` be the pooled two-sample t-statistic of
`δ_{ii',·}` between groups, and `t*_i` the oracle pooled t-statistic from `x^a_{ij}`.

The main result (`superDelta_oracle_limit`) is Theorem 1: with a common variance
`σ² > 0` and `k` in the set `S₀` of non-differentially expressed genes, the
conditional mean of `t_{ik}` given the noise of gene `i` tracks
`√(sᵢ/(sᵢ + σ²)) t*_i` with vanishing remainder, as does the conditional median
when `d_i = 0`, in probability, while the factor tends to `1/√2` almost surely.

The median-fold-trim representative statistic `t^MFTM_i` and the global-normalization
bias identity are methodological context for the theorem and are not stated here.
-/

@[expose] public section

namespace WantedExt.Biology.SuperDeltaOracleWanted

open MeasureTheory ProbabilityTheory
open Topology Filter

/-- Per-gene noise array: group (`0` for A, `1` for B) and sample index within that
group's infinite noise sequence, to a noise value. At stage `n`, group `a` uses the
first `N a n` terms of its sequence. -/
abbrev GeneNoise := (Fin 2 × ℕ) → ℝ

/-- Law of one gene's noise array: the product of centred Gaussian laws with
variance `σ2` over all group/sample coordinates. -/
noncomputable def noiseLaw (σ2 : NNReal) : Measure GeneNoise :=
  Measure.infinitePi (fun _ : Fin 2 × ℕ => gaussianReal 0 σ2)

/-- Sample mean of the first `n` terms of `x`. Totalized at `n = 0`. -/
noncomputable def sampleMean (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, x j) / (n : ℝ)

/-- Sum of squared deviations of the first `n` terms of `x` about `xbar`. -/
noncomputable def sumSqDev (n : ℕ) (x : ℕ → ℝ) (xbar : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (x j - xbar) ^ 2

/-- Pooled sample variance of samples `xA`, `xB` of sizes `nA`, `nB`:
`(SSD_A + SSD_B) / (nA + nB - 2)`. Totalized when `nA + nB ≤ 2`. -/
noncomputable def pooledVar (nA nB : ℕ) (xA xB : ℕ → ℝ) : ℝ :=
  (sumSqDev nA xA (sampleMean nA xA) + sumSqDev nB xB (sampleMean nB xB)) /
    ((nA + nB - 2 : ℕ) : ℝ)

/-- Pooled two-sample t-statistic: `(xbarA - xbarB) / √(s²_p (1/nA + 1/nB))`,
with `s²_p` the pooled sample variance. Totalized at zero denominator. -/
noncomputable def pooledT (nA nB : ℕ) (xA xB : ℕ → ℝ) : ℝ :=
  (sampleMean nA xA - sampleMean nB xB) /
    Real.sqrt (pooledVar nA nB xA xB * (1 / (nA : ℝ) + 1 / (nB : ℝ)))

/-- Oracle expression `x^a_{gj} = μ^a_g + ε^a_{gj}` of gene `g` in group `a`,
sample `j`. -/
noncomputable def oracleExpr (μ : ℕ → Fin 2 → ℝ) (g : ℕ) (e : GeneNoise)
    (a : Fin 2) (j : ℕ) : ℝ :=
  μ g a + e (a, j)

/-- Super-delta difference `δ^a_{ik,j} = (μ^a_i - μ^a_k) + (ε^a_{ij} - ε^a_{kj})`
for the pair `(i, k)`; the shared sample effect `α^a_j` cancels. -/
noncomputable def pairDiff (μ : ℕ → Fin 2 → ℝ) (i k : ℕ) (ei ek : GeneNoise)
    (a : Fin 2) (j : ℕ) : ℝ :=
  (μ i a - μ k a) + (ei (a, j) - ek (a, j))

/-- Pooled sample variance `sᵢ` of the oracle expressions of gene `i` at stage `n`. -/
noncomputable def oracleVar (μ : ℕ → Fin 2 → ℝ) (i : ℕ) (NA NB : ℕ → ℕ)
    (n : ℕ) (ei : GeneNoise) : ℝ :=
  pooledVar (NA n) (NB n) (fun j => oracleExpr μ i ei 0 j)
    (fun j => oracleExpr μ i ei 1 j)

/-- Oracle pooled t-statistic `t*ᵢ` of gene `i` at stage `n`. -/
noncomputable def oracleT (μ : ℕ → Fin 2 → ℝ) (i : ℕ) (NA NB : ℕ → ℕ)
    (n : ℕ) (ei : GeneNoise) : ℝ :=
  pooledT (NA n) (NB n) (fun j => oracleExpr μ i ei 0 j)
    (fun j => oracleExpr μ i ei 1 j)

/-- Pooled two-sample t-statistic `t_{ik}` of the super-delta differences at
stage `n`. -/
noncomputable def pairT (μ : ℕ → Fin 2 → ℝ) (i k : ℕ) (NA NB : ℕ → ℕ)
    (n : ℕ) (ei ek : GeneNoise) : ℝ :=
  pooledT (NA n) (NB n) (fun j => pairDiff μ i k ei ek 0 j)
    (fun j => pairDiff μ i k ei ek 1 j)

/-- Shrinkage factor `√(s / (s + σ²))`. -/
noncomputable def shrinkFactor (s σ2 : ℝ) : ℝ :=
  Real.sqrt (s / (s + σ2))

/-- Conditional mean `E(t_{ik} | ε_{i·})`: integral of `t_{ik}` over the noise of
gene `k`, holding the noise `ei` of gene `i` fixed. -/
noncomputable def condMeanT (μ : ℕ → Fin 2 → ℝ) (i k : ℕ) (NA NB : ℕ → ℕ)
    (σ2 : NNReal) (n : ℕ) (ei : GeneNoise) : ℝ :=
  ∫ ek, pairT μ i k NA NB n ei ek ∂(noiseLaw σ2)

/-- Median of a real law: the infimum of points whose upper tail is no heavier
than their lower bulk. For a probability law this is a median in the usual sense;
totalized for other measures. -/
noncomputable def lawMedian (ν : Measure ℝ) : ℝ :=
  sInf {x : ℝ | ν (Set.Ioi x) ≤ ν (Set.Iic x)}

/-- Conditional median `Med(t_{ik} | ε_{i·})`: median of the law of `t_{ik}` as the
noise of gene `k` varies, holding the noise `ei` of gene `i` fixed. -/
noncomputable def condMedianT (μ : ℕ → Fin 2 → ℝ) (i k : ℕ) (NA NB : ℕ → ℕ)
    (σ2 : NNReal) (n : ℕ) (ei : GeneNoise) : ℝ :=
  lawMedian (Measure.map (fun ek => pairT μ i k NA NB n ei ek) (noiseLaw σ2))

/-- **Super-delta oracle limit (Theorem 1).** Assume a common gene variance `σ² > 0`,
a pairing gene `k` in the set `S₀` of non-differentially expressed genes, and group
sizes `N_A n`, `N_B n` tending to infinity, with each group's samples the first
terms of one noise sequence. Let `sᵢ` be the pooled sample variance of the oracle
expressions of gene `i` and `t*ᵢ` the oracle pooled t-statistic. Then, as `N → ∞`,
for almost every realization of the noise of gene `i`: the conditional mean of the
pairwise statistic `t_{ik}` given that noise differs from `√(sᵢ/(sᵢ + σ²)) t*ᵢ` by
a remainder tending to zero; if `dᵢ = 0`, the conditional median does too, in
probability; and the factor `√(sᵢ/(sᵢ + σ²))` tends to `1/√2` almost surely.

Source: Y. Liu, J. Zhang, X. Qiu, "Super-delta: a new differential gene expression
analysis procedure with robust data normalization", BMC Bioinformatics 18 (2017) 582,
Theorem 1, `https://doi.org/10.1186/s12859-017-1992-2`; the factor `√(sᵢ/(sᵢ + σ²))`
is that of the last forms of Equations (11) and (19) of its Additional file 1. -/
public theorem_wanted superDelta_oracle_limit
    (μ : ℕ → Fin 2 → ℝ) (S₀ : Set ℕ) (i k : ℕ)
    (NA NB : ℕ → ℕ) (σ2 : NNReal)
    (hσ : σ2 ≠ 0)
    (hik : i ≠ k)
    (hS₀ : ∀ g ∈ S₀, μ g 0 = μ g 1)
    (hk : k ∈ S₀)
    (hNA : Tendsto NA atTop atTop)
    (hNB : Tendsto NB atTop atTop) :
    (∀ᵐ ei ∂(noiseLaw σ2),
      Tendsto (fun n => condMeanT μ i k NA NB σ2 n ei -
        shrinkFactor (oracleVar μ i NA NB n ei) σ2 * oracleT μ i NA NB n ei)
        atTop (𝓝 0))
    ∧ ((μ i 0 - μ i 1 = 0) →
      TendstoInMeasure (noiseLaw σ2)
        (fun n ei => condMedianT μ i k NA NB σ2 n ei -
          shrinkFactor (oracleVar μ i NA NB n ei) σ2 * oracleT μ i NA NB n ei)
        atTop (fun _ => 0))
    ∧ (∀ᵐ ei ∂(noiseLaw σ2),
      Tendsto (fun n => shrinkFactor (oracleVar μ i NA NB n ei) σ2)
        atTop (𝓝 (1 / Real.sqrt 2)))

end WantedExt.Biology.SuperDeltaOracleWanted
