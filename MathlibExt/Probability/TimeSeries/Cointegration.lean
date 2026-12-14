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

`IsI0` is a causal moving-average representation `Y_t = m + ∑_{j≥0} Ψ_j(ε_{t-j})` (as an a.e.
equality, since the series need not converge everywhere), driven by innovations `ε` valued in
a possibly *different* space `Fin k → ℝ` than `Y`'s own space `E` (so that a real-valued linear
combination `β^T X_t` of a vector `I(1)` process can still be driven by genuinely
vector-valued innovations, rather than forcing `Y`'s own driving noise to live in `Y`'s space).
The innovations are i.i.d., mean-zero, square-integrable, with a *nondegenerate* covariance (no
nonzero linear functional of them is a.e. constant: this rules out padding `ε` with an inert
extra coordinate solely to make `Ψ(1) ≠ 0` hold with no corresponding genuine randomness), the
weighted coefficients are absolutely summable (`∑_j j ‖Ψ_j‖ < ∞`), and the long-run impact is
nonzero (`∑_j Ψ_j ≠ 0`).

`IsStationary` is strict stationarity: for every shift, the law of the *whole* shifted sequence
(as a random element of `ℤ → E`) equals the law of the unshifted sequence. `IsI1` is the
negation of `IsStationary` together with an `I(0)` first difference. `cointegratingVectors` is
the set of `β` with `β^T X` stationary; `cointegratingRank` is the dimension of its span;
`IsCointegratingMatrix` is a `p × r` matrix whose columns are a basis of that span.

## ii. Key results

- `MathlibExt.Probability.TimeSeries.Cointegration.IsI0`: integration of order zero.
- `MathlibExt.Probability.TimeSeries.Cointegration.IsStationary`: strict stationarity.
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

Derived here from the following (see individual docstrings for exact attribution of each
clause; none of them states this formalization verbatim):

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
representation `Y_t = m + ∑_{j≥0} Ψ_j(ε_{t-j})` (an a.e. equality for every `t`, since the
series need not converge everywhere) with innovations `ε` valued in `Fin k → ℝ` (a space that
may differ from `Y`'s own space `E`, so a real-valued combination of a vector process can still
be driven by vector-valued innovations) that are independent, identically distributed,
mean-zero, square-integrable, with nondegenerate covariance (`∀ v ≠ 0, 0 < Var (v ∘ ε_0)`: no
nonzero linear functional of the innovations is a.e. constant), absolutely summable weighted
coefficients `∑_j j ‖Ψ_j‖ < ∞`, and nonzero long-run impact `∑_j Ψ_j ≠ 0`.

The page states the i.i.d., mean-zero, finite-covariance, summability and nonzero
long-run-impact clauses, fixing no dimension for the innovations. It does not state the
nondegenerate-covariance clause; without it, a zero innovation coordinate could make
`Ψ(1) ≠ 0` hold with no genuine driving randomness (page-problem issue filed).

Source: Robert F. Engle and C. W. J. Granger, Econometrica 55(2):251-276, 1987, Section 2
(p. 252, the `I(d)` definition) and Section 3, Eq. (3.1), p. 254 (the moving-average form
`(1-B)x_t = C(B)ε_t`; its N-dimensional innovation form `z_t = K(B)ε_t`, p. 256), with the
nondegenerate-covariance clause above derived here, not stated by the source.
doi:10.2307/1913236. -/
def IsI0 {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : ℤ → Ω → E) (μ : Measure Ω) : Prop :=
  ∃ (k : ℕ) (m : E) (Ψ : ℕ → (Fin k → ℝ) →L[ℝ] E) (ε : ℤ → Ω → Fin k → ℝ),
    iIndepFun ε μ ∧
      (∀ t, IdentDistrib (ε t) (ε 0) μ μ) ∧
      MemLp (ε 0) 2 μ ∧
      (∫ ω, ε 0 ω ∂μ) = 0 ∧
      (∀ v : (Fin k → ℝ) →L[ℝ] ℝ, v ≠ 0 → 0 < variance (fun ω => v (ε 0 ω)) μ) ∧
      Summable (fun j : ℕ => (j : ℝ) * ‖Ψ j‖) ∧
      (∑' j : ℕ, Ψ j) ≠ 0 ∧
      ∀ t : ℤ, Y t =ᵐ[μ] fun ω => m + ∑' j : ℕ, Ψ j (ε (t - (j : ℤ)) ω)

/-- **Strict stationarity**: for every integer shift `k`, the law of the whole shifted
sequence `(t ↦ X (t + k))`, as a random element of `ℤ → E`, equals the law of the whole
unshifted sequence `(t ↦ X t)`.

Source: introduced here; the page uses "stationary" and "nonstationary" without defining
them, and strict stationarity is the choice made here. -/
def IsStationary {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (X : ℤ → Ω → E) (μ : Measure Ω) : Prop :=
  ∀ k : ℤ, IdentDistrib (fun ω (t : ℤ) => X (t + k) ω) (fun ω (t : ℤ) => X t ω) μ μ

/-- **Integration of order one**, `X_t ~ I(1)`: `X` is not strictly stationary (`IsStationary`)
while its first difference `ΔX_t = X_t - X_{t-1}` satisfies `ΔX ~ I(0)` (with its built-in
nonzero long-run impact). The page indexes time by `t ≥ 0`; this file indexes it by all of
`ℤ`, so that a first difference at `t = 0` is defined.

Source: Robert F. Engle and C. W. J. Granger, Econometrica 55(2):251-276, 1987, Section 2,
doi:10.2307/1913236. -/
def IsI1 {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (X : ℤ → Ω → E) (μ : Measure Ω) : Prop :=
  ¬ IsStationary X μ ∧ IsI0 (fun t => X t - X (t - 1)) μ

/-! ## B. Cointegration -/

/-- **Engle-Granger cointegration**: an `I(1)` `ℝ^p`-valued process `X` is cointegrated if
there is a nonzero `β ∈ ℝ^p` with `β^T X_t` stationary (`I(0)`). The page indexes time by
`t ≥ 0`; this file indexes it by all of `ℤ` (see `IsI1`).

The page requires `X` to be `I(1)` as a vector; Engle and Granger's own `CI(d, b)` (p. 253)
instead requires each *component* of `X` to be `I(d)` individually, a related but different
condition. This formalizes the page's own bullet, not Engle-Granger's `CI(d, b)` verbatim.

Source: Robert F. Engle and C. W. J. Granger, Econometrica 55(2):251-276, 1987, Section 2,
doi:10.2307/1913236. -/
def IsCointegrated {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (X : ℤ → Ω → (Fin p → ℝ))
    (μ : Measure Ω) : Prop :=
  IsI1 X μ ∧ ∃ β : Fin p → ℝ, β ≠ 0 ∧ IsI0 (fun t ω => ∑ i, β i * X t ω i) μ

/-- The **cointegrating vectors** of `X`: the `β` with `β^T X` stationary (`I(0)`).

Source: introduced here; not separately named on the page, which only names the span of
this set. -/
def cointegratingVectors {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (X : ℤ → Ω → (Fin p → ℝ))
    (μ : Measure Ω) : Set (Fin p → ℝ) :=
  {β | IsI0 (fun t ω => ∑ i, β i * X t ω i) μ}

/-- The **cointegrating rank** of `X`: the dimension of the linear subspace spanned by its
cointegrating vectors.

Source: Robert F. Engle and C. W. J. Granger, Econometrica 55(2):251-276, 1987, p. 254: "it
will be assumed that there are exactly r linearly independent co-integrating vectors, with
r ≤ N - 1, which are gathered together into the N × r array α. By construction the rank of α
will be r which will be called the 'co-integrating rank' of x_t." -/
noncomputable def cointegratingRank {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (X : ℤ → Ω → (Fin p → ℝ)) (μ : Measure Ω) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (cointegratingVectors X μ))

/-- `β : Matrix (Fin p) (Fin r) ℝ` is a **cointegrating matrix** of `X`: its columns form a
basis of the linear subspace spanned by `X`'s cointegrating vectors.

Source: introduced here; not separately named on the page, which only names a cointegrating
matrix in passing ("any `p × r` matrix β whose columns form a basis of that subspace"). -/
def IsCointegratingMatrix {Ω : Type*} [MeasurableSpace Ω] {p r : ℕ}
    (X : ℤ → Ω → (Fin p → ℝ)) (μ : Measure Ω) (β : Matrix (Fin p) (Fin r) ℝ) : Prop :=
  LinearIndependent ℝ (fun j : Fin r => fun i : Fin p => β i j) ∧
    Submodule.span ℝ (Set.range fun j : Fin r => fun i : Fin p => β i j) =
      Submodule.span ℝ (cointegratingVectors X μ)

end MathlibExt.Probability.TimeSeries.Cointegration
