/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrated vector processes and Engle-Granger cointegration

A vector time series `X_t ∈ ℝ^p` whose components are integrated of order one (`I(1)`) is
cointegrated if there is a nonzero linear combination `β^T X_t` that is stationary (`I(0)`),
representing a long-run equilibrium relation (Engle and Granger 1987).

## i. Overview

`IsI0` is a causal moving-average representation `Y_t = m + ∑_{j≥0} Ψ_j ε_{t-j}` (as an a.e.
equality, since the series need not converge everywhere) with i.i.d., mean-zero,
square-integrable innovations `ε`, absolutely summable weighted coefficients
`∑_j j ‖Ψ_j‖ < ∞`, and nonzero long-run impact `∑_j Ψ_j ≠ 0`. `totalVariance` is
`E‖Y_t - E[Y_t]‖²`, the trace of the covariance matrix at time `t`; `IsI1` is nonstationary
(`totalVariance` not constant over time, as for a random walk) with `I(0)` first difference.
`cointegratingVectors` is the set of `β` with `β^T X` stationary; `cointegratingRank` is the
dimension of its span; `IsCointegratingMatrix` is a `p × r` matrix whose columns are a basis
of that span.

## ii. Key results

- `MathlibExt.Probability.TimeSeries.Cointegration.IsI0`: integration of order zero.
- `MathlibExt.Probability.TimeSeries.Cointegration.totalVariance`: `E‖Y_t - E[Y_t]‖²`.
- `MathlibExt.Probability.TimeSeries.Cointegration.IsI1`: integration of order one.
- `MathlibExt.Probability.TimeSeries.Cointegration.IsCointegrated`: Engle-Granger
  cointegration of a vector process.
- `MathlibExt.Probability.TimeSeries.Cointegration.cointegratingVectors`,
  `cointegratingRank`, `IsCointegratingMatrix`: the cointegrating space, its rank, and a
  cointegrating matrix.

## iii. Table of contents

- A. Integration of order zero and one
- B. Cointegration

## iv. References

- Robert F. Engle and C. W. J. Granger, "Co-Integration and Error Correction:
  Representation, Estimation, and Testing", Econometrica 55(2):251-276, 1987,
  doi:10.2307/1913236, Section 2.
- Søren Johansen, "Estimation and Hypothesis Testing of Cointegration Vectors in Gaussian
  Vector Autoregressive Models", Econometrica 59(6):1551-1580, 1991, doi:10.2307/2938278,
  Section 2.

## A. Integration of order zero and one
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.TimeSeries.Cointegration

/-- **Integration of order zero**, `Y_t ~ I(0)`: `Y` admits a causal moving-average
representation `Y_t = m + ∑_{j≥0} Ψ_j(ε_{t-j})` (an a.e. equality in `t`) with innovations `ε`
that are independent, identically distributed, mean-zero and square-integrable, absolutely
summable weighted coefficients `∑_j j ‖Ψ_j‖ < ∞`, and nonzero long-run impact
`∑_j Ψ_j ≠ 0`.

Source: Robert F. Engle and C. W. J. Granger, Econometrica 55(2):251-276, 1987, Section 2,
doi:10.2307/1913236. -/
def IsI0 {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    (Y : ℤ → Ω → E) (μ : Measure Ω) : Prop :=
  ∃ (m : E) (Ψ : ℕ → E →L[ℝ] E) (ε : ℤ → Ω → E),
    iIndepFun ε μ ∧
      (∀ t, IdentDistrib (ε t) (ε 0) μ μ) ∧
      MemLp (ε 0) 2 μ ∧
      (∫ ω, ε 0 ω ∂μ) = 0 ∧
      Summable (fun j : ℕ => (j : ℝ) * ‖Ψ j‖) ∧
      (∑' j : ℕ, Ψ j) ≠ 0 ∧
      ∀ t : ℤ, Y t =ᵐ[μ] fun ω => m + ∑' j : ℕ, Ψ j (ε (t - (j : ℤ)) ω)

/-- The total variance `E‖Y_t - E[Y_t]‖²` of `Y` at time `t`: the trace of its covariance
matrix. A process with non-constant `totalVariance`, such as a random walk, is nonstationary
(`IsI1`'s witness of nonstationarity). -/
noncomputable def totalVariance {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    (Y : ℤ → Ω → E) (μ : Measure Ω) (t : ℤ) : ℝ :=
  ∫ ω, ‖Y t ω - (∫ ω', Y t ω' ∂μ)‖ ^ 2 ∂μ

/-- **Integration of order one**, `X_t ~ I(1)`: `X` is nonstationary (`totalVariance X μ` is
not constant over time) while its first difference `ΔX_t = X_t - X_{t-1}` satisfies
`ΔX ~ I(0)` (with its built-in nonzero long-run impact).

Source: Robert F. Engle and C. W. J. Granger, Econometrica 55(2):251-276, 1987, Section 2,
doi:10.2307/1913236. -/
def IsI1 {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) : Prop :=
  (¬ ∃ c : ℝ, ∀ t, totalVariance X μ t = c) ∧ IsI0 (fun t => X t - X (t - 1)) μ

/-! ## B. Cointegration -/

/-- **Engle-Granger cointegration**: an `I(1)` `ℝ^p`-valued process `X` is cointegrated if
there is a nonzero `β ∈ ℝ^p` with `β^T X_t` stationary (`I(0)`).

Source: Robert F. Engle and C. W. J. Granger, Econometrica 55(2):251-276, 1987, Section 2,
doi:10.2307/1913236. -/
def IsCointegrated {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (X : ℤ → Ω → (Fin p → ℝ))
    (μ : Measure Ω) : Prop :=
  IsI1 X μ ∧ ∃ β : Fin p → ℝ, β ≠ 0 ∧ IsI0 (fun t ω => ∑ i, β i * X t ω i) μ

/-- The **cointegrating vectors** of `X`: the `β` with `β^T X` stationary (`I(0)`). -/
def cointegratingVectors {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (X : ℤ → Ω → (Fin p → ℝ))
    (μ : Measure Ω) : Set (Fin p → ℝ) :=
  {β | IsI0 (fun t ω => ∑ i, β i * X t ω i) μ}

/-- The **cointegrating rank** of `X`: the dimension of the linear subspace spanned by its
cointegrating vectors. -/
noncomputable def cointegratingRank {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (X : ℤ → Ω → (Fin p → ℝ)) (μ : Measure Ω) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (cointegratingVectors X μ))

/-- `β : Matrix (Fin p) (Fin r) ℝ)` is a **cointegrating matrix** of `X`: its columns form a
basis of the linear subspace spanned by `X`'s cointegrating vectors. -/
def IsCointegratingMatrix {Ω : Type*} [MeasurableSpace Ω] {p r : ℕ}
    (X : ℤ → Ω → (Fin p → ℝ)) (μ : Measure Ω) (β : Matrix (Fin p) (Fin r) ℝ) : Prop :=
  LinearIndependent ℝ (fun j : Fin r => fun i : Fin p => β i j) ∧
    Submodule.span ℝ (Set.range fun j : Fin r => fun i : Fin p => β i j) =
      Submodule.span ℝ (cointegratingVectors X μ)

end MathlibExt.Probability.TimeSeries.Cointegration
