/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.ADMIXTOOLS
public import MathlibExt.Probability.LindebergFeller
public import MathlibExt.Probability.Statistics.Slutsky
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.IdentDistrib

/-! # Central limit theorem for the D-statistic over independent sites -/

@[expose] public section

namespace WantedExt.Biology.DStatisticCLTWanted

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Biology.PopulationGenetics.FStatistics
open scoped Topology

/-- Root-to-leaf edge indicators for `(((H₁,H₂),H₃),H₄)`, with populations indexed
by `0,1,2,3`. Edges are root–H₁₂₃, root–H₄, H₁₂₃–H₁₂, H₁₂₃–H₃,
H₁₂–H₁ and H₁₂–H₂, in that order. -/
def treeWeight (p : Fin 4) (e : Fin 6) : ℝ :=
  ![![1, 0, 1, 0, 1, 0], ![1, 0, 1, 0, 0, 1],
    ![1, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0]] p e

/-- The depth of the child endpoint of each of the six tree edges. -/
def edgeDepth (e : Fin 6) : ℕ := ![1, 1, 2, 2, 3, 3] e

/-- Frequency along a lineage after the edges through depth `t` have evolved.
Under `hweights`, depth `0` is the root and every depth at least `3` is `M.freq p`.
Lineages that reach a leaf earlier remain constant. -/
def lineageFrequency {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : DriftModel μ (Fin 6) (Fin 4)) (p : Fin 4) (t : ℕ) : Ω → ℝ :=
  fun ω => M.root ω + ∑ e, if edgeDepth e ≤ t then M.weight p e * M.incr e ω else 0

/-- The unpolarized `BABA - ABBA` numerator at one site: for frequencies `q`,
`(q 0 - q 1) * (q 2 - q 3)`. -/
def siteX (q : Fin 4 → ℝ) : ℝ := (q 0 - q 1) * (q 2 - q 3)

/-- The D-statistic denominator at one site: for frequencies `q`,
`(q 0 + q 1 - 2 * q 0 * q 1) * (q 2 + q 3 - 2 * q 2 * q 3)`. -/
def siteY (q : Fin 4 → ℝ) : ℝ :=
  (q 0 + q 1 - 2 * q 0 * q 1) * (q 2 + q 3 - 2 * q 2 * q 3)

/-- The ratio `(∑ i ∈ Finset.range M, X i ω) / ∑ i ∈ Finset.range M, Y i ω` of the numerator and
denominator sums over the first `M` sites. Real division gives `0` when the denominator vanishes;
this is a junk value outside the finite-sample statistical domain, without a positivity
assumption. -/
noncomputable def dStatistic {Ω : Type*} (X Y : ℕ → Ω → ℝ) (M : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range M, X i ω) / ∑ i ∈ Finset.range M, Y i ω

/-- Sum of numerator variances over the first `M` sites. -/
noncomputable def varianceSum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (M : ℕ) : ℝ :=
  ∑ i ∈ Finset.range M, variance (X i) μ

/-- Conditions (9)–(11): divergent numerator variance, positive limiting mean
denominator, and vanishing variance of the mean denominator. -/
def CLTConditions {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : ℕ → Ω → ℝ) (γ : ℝ) : Prop :=
  Tendsto (varianceSum μ X) atTop atTop ∧
    0 < γ ∧
    Tendsto (fun M => (∑ i ∈ Finset.range M, ∫ ω, Y i ω ∂μ) / (M : ℝ))
      atTop (𝓝 γ) ∧
    Tendsto (fun M => (∑ i ∈ Finset.range M, variance (Y i) μ) / (M : ℝ) ^ 2)
      atTop (𝓝 0)

/-- Convergence of `γ M / √v_M · D_M` in distribution to the standard normal. -/
def StandardNormalLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : ℕ → Ω → ℝ) (γ : ℝ) : Prop :=
  TendstoInDistribution
    (fun (M : ℕ) ω => (γ * (M : ℝ) / Real.sqrt (varianceSum μ X M)) * dStatistic X Y M ω)
    atTop (fun z : ℝ => z) (fun _ => μ) (gaussianReal 0 1)

/-- **Central limit theorem for the D-statistic over independent sites.**
Four populations follow the no-gene-flow tree `(((H₁,H₂),H₃),H₄)`.
The fixed path indicators `hweights` encode this topology; `hmartingale` requires
the frequency on each lineage to be a martingale for its site's filtration.
`DriftModel` supplies square-integrable root and edge increments and orthogonal
mixed second moments on distinct edges, as in the independent-branch drift model.
Frequencies (or unbiased estimates satisfying these same hypotheses) lie in `[0,1]`
almost surely. Explicit measurability and a probability measure ensure genuine
expectations and finite second moments, rather than totalized nonintegrable integrals.

For `X_i = (x₁ᵢ-x₂ᵢ)(x₃ᵢ-x₄ᵢ)` and
`Y_i = (x₁ᵢ+x₂ᵢ-2x₁ᵢx₂ᵢ)(x₃ᵢ+x₄ᵢ-2x₃ᵢx₄ᵢ)`, every `X_i` has mean zero,
`|X_i| ≤ 1`, `Y_i ≥ 0`, and `D_M ∈ [-1,1]` almost surely.
Under `CLTConditions`, `γ M / √v_M · D_M` converges in distribution to `N(0,1)`.
If the pairs `(X_i,Y_i)` are identically distributed and `Var(X₀) > 0`, site
independence gives the i.i.d. specialization: all three conditions hold with
`γ = E[Y₀] > 0`, and the same normal limit follows. No independence between
`X_i` and `Y_i` within one site is assumed. Zero denominators use the convention
in `dStatistic`; positivity of the limiting denominator suffices for Slutsky.

The tree numerator prerequisite is
`DriftModel.integral_sampleExpect_abba_eq_baba`; the asymptotic prerequisites are
`ProbabilityTheory.lindeberg_feller_clt_triangular` and
`MeasureTheory.TendstoInDistribution.div_of_tendstoInMeasure_const`.

Source: S. Soraggi, C. Wiuf and A. Albrechtsen, "Powerful Inference with the
D-Statistic on Low-Coverage Whole-Genome Data", G3: Genes, Genomes, Genetics (2018),
Appendix 1, Theorem 1, equation (8), conditions (9)–(11), and Theorem 5,
https://doi.org/10.1534/g3.117.300192. -/
public theorem_wanted dStatistic_central_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4)) (ℱ : ℕ → Filtration ℕ mΩ)
    (hweights : ∀ i, (models i).weight = treeWeight)
    (hmartingale : ∀ i p, Martingale (lineageFrequency (models i) p) (ℱ i) μ)
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ) :
    let X : ℕ → Ω → ℝ := fun i ω => siteX (fun p => (models i).freq p ω)
    let Y : ℕ → Ω → ℝ := fun i ω => siteY (fun p => (models i).freq p ω)
    (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
    (∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1 ∧ 0 ≤ Y i ω) ∧
    (∀ M, ∀ᵐ ω ∂μ, dStatistic X Y M ω ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ γ : ℝ, CLTConditions μ X Y γ → StandardNormalLimit μ X Y γ) ∧
    ((∀ i, IdentDistrib (fun ω => (X i ω, Y i ω))
        (fun ω => (X 0 ω, Y 0 ω)) μ μ) →
      0 < variance (X 0) μ →
      CLTConditions μ X Y (∫ ω, Y 0 ω ∂μ) ∧
        StandardNormalLimit μ X Y (∫ ω, Y 0 ω ∂μ))

end WantedExt.Biology.DStatisticCLTWanted
