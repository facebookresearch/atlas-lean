/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.Normalization
public import MathlibExt.Probability.Statistics.LinearModel.Sampling
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Compositional bias of CLR regression coefficients -/

@[expose] public section

namespace WantedExt.Biology.CompositionalBiasWanted

open Matrix MeasureTheory
open MathlibExt.Biology.Omics.Normalization
open MathlibExt.Probability.Statistics.LinearModel
open scoped BigOperators

/-- Fixed regression design with columns ordered as interest, intercept, adjustments. -/
def design {n d : ℕ} (u : Fin n → ℝ) (c : Fin n → Fin d → ℝ) :
    Matrix (Fin n) (Fin (d + 2)) ℝ :=
  fun s => vecCons (u s) (vecCons 1 (c s))

/-- Combined absolute-abundance and observation error, centered across taxa in each sample. -/
noncomputable def centeredError {Ω : Type*} {m n : ℕ}
    (ε e : Ω → Fin m → Fin n → ℝ) (ω : Ω) (i : Fin m) (s : Fin n) : ℝ :=
  ε ω i s + e ω i s - (𝔼 j, (ε ω j s + e ω j s))

/-- For positive absolute abundances and observed counts obeying the log-linear and relative
abundance observation models, CLR has exactly the coefficients centered across taxa.
The OLS interest coefficient therefore has expectation `α i - αbar`, with bias `-αbar`
relative to `α i`; that bias is nonzero precisely when the mean differential effect is nonzero.
Under the absolute null `α i = 0`
its expectation is `-αbar`.

Taxa are nonempty and all index sets are finite. Counts are represented as positive reals,
including positive integer counts by coercion. For unbiasedness, the design is fixed with
invertible Gram matrix and the combined centered errors are integrable with mean zero on a
probability space. These are the first-moment hypotheses of
`MathlibExt.Probability.Statistics.LinearModel.integral_olsEstimator`; no Gaussian law or
independence is required. The adjustment coefficient vector includes the intercept first.

Source: H. Zhou, K. He, J. Chen, X. Zhang, "LinDA: linear models for differential abundance
analysis of microbiome compositional data", Genome Biology 23 (2022), 95, Methods,
equations (1)–(5), https://doi.org/10.1186/s13059-022-02655-5. -/
public theorem_wanted clr_regression_compositional_bias {m n d : ℕ} (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → Fin n → PosComposition (Fin m))
    (u : Fin n → ℝ) (c : Fin n → Fin d → ℝ)
    (α : Fin m → ℝ) (β : Fin m → Fin (d + 1) → ℝ)
    (ε e : Ω → Fin m → Fin n → ℝ)
    (hlog : ∀ ω i s, Real.log ((X ω s).1 i) =
      u s * α i + vecCons 1 (c s) ⬝ᵥ β i + ε ω i s)
    (hobs : ∀ ω i s,
      Real.log ((Y ω s).1 i / ∑ j, (Y ω s).1 j) =
        Real.log ((X ω s).1 i / ∑ j, (X ω s).1 j) + e ω i s)
    (hdesign : IsUnit ((design u c)ᵀ * design u c))
    (hint : ∀ i s, Integrable (fun ω => centeredError ε e ω i s) μ)
    (hmean : ∀ i s, ∫ ω, centeredError ε e ω i s ∂μ = 0) :
    let αbar : ℝ := 𝔼 i, α i
    let βbar : Fin (d + 1) → ℝ := 𝔼 i, β i
    (∀ ω i s,
      clr (Y ω s) i =
        Real.log ((Y ω s).1 i / (∏ j, (Y ω s).1 j) ^ (1 / (m : ℝ))) ∧
      clr (Y ω s) i = u s * (α i - αbar) +
        vecCons 1 (c s) ⬝ᵥ (β i - βbar) + centeredError ε e ω i s) ∧
    (∀ i,
      (∫ ω, olsEstimator (design u c) (fun s => clr (Y ω s) i) ∂μ) =
        vecCons (α i - αbar) (β i - βbar) ∧
      (∫ ω, olsEstimator (design u c) (fun s => clr (Y ω s) i) 0 ∂μ) =
        α i - αbar ∧
      (∫ ω, olsEstimator (design u c) (fun s => clr (Y ω s) i) 0 ∂μ) - α i =
        -αbar ∧
      ((∫ ω, olsEstimator (design u c) (fun s => clr (Y ω s) i) 0 ∂μ) - α i ≠ 0 ↔
        αbar ≠ 0) ∧
      (α i = 0 →
        (∫ ω, olsEstimator (design u c) (fun s => clr (Y ω s) i) 0 ∂μ) = -αbar))

end WantedExt.Biology.CompositionalBiasWanted
