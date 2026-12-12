/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.TransferEntropy
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace InformationTheory.GaussianGranger

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The target history of length `k` at time `t`, including all vector coordinates:
`lagHistory X k t ω (a, i) = X (t - (a.val : ℤ) - 1) ω i`.
Observations are strictly before `t`, newest first; `k = 0` gives an empty history. -/
def lagHistory {Ω : Type*} {m : ℕ} (X : ℤ → Ω → Fin m → ℝ) (k : ℕ) (t : ℤ)
    (ω : Ω) : (Fin k × Fin m) → ℝ :=
  fun j ↦ X (t - (j.1.val : ℤ) - 1) ω j.2

/-- Differential transfer entropy from source history `W` to target `U`, given target
history `V`, in nats. Set `κfull = condDistrib U (fun a ↦ (V a, W a)) μ` and
`κrest = condDistrib U V μ`. The exact formula is
`∫ past, (klDiv (κfull past) (κrest past.1)).toReal ∂(μ.map (fun a ↦ (V a, W a)))`:
the divergence direction is KL(full ‖ restricted), using the natural logarithm.

This is a total real-valued definition: an infinite divergence becomes zero under
`ENNReal.toReal`, and a non-integrable real integrand makes the integral zero.
It identifies with conditional mutual information `I(U; W | V)` when `κrest` and
`κfull` are genuine conditional laws of `U` given `V` and `(V, W)`, respectively,
and the divergence is finite almost everywhere and its real value is integrable
with respect to the joint history law. The conditional-law interpretation requires
the appropriate a.e. measurability hypotheses. -/
noncomputable def differentialTransferEntropy {Ω β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] {m : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → Fin m → ℝ) (V : Ω → β) (W : Ω → γ) : ℝ :=
  ∫ past : β × γ,
    (klDiv (condDistrib U (fun a ↦ (V a, W a)) μ past)
      (condDistrib U V μ past.1)).toReal ∂(μ.map (fun a ↦ (V a, W a)))

/-- The matrix with `(i, j)` entry
`Cov_{condDistrib U V μ v}(fun x ↦ x i, fun x ↦ x j)`.
When this kernel is a genuine conditional law, it is the covariance matrix of `U`
given the history value `v`, for `μ.map V`-almost every `v`. -/
noncomputable def pastConditionalCovariance {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → Fin m → ℝ) (V : Ω → β) (v : β) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ covariance (fun x : Fin m → ℝ ↦ x i) (fun x ↦ x j)
    (condDistrib U V μ v)

/-- The prediction-error covariance matrix `Cov_μ(U - A V)`: its `(i, j)` entry is
`Cov_μ(U_i - ∑ a, A_{ia} V_a, U_j - ∑ a, A_{ja} V_a)`, with each coordinate
evaluated at the same sample. Thus the linear predictor is `A V` and its error is
`U - A V`. For square-integrable vectors under a probability measure, adding an
affine intercept `b` gives error `U - (b + A V)` with the same covariance matrix. -/
noncomputable def predictionErrorCovariance {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {m : ℕ} (μ : Measure Ω) (U : Ω → Fin m → ℝ) (V : Ω → ι → ℝ)
    (A : Matrix (Fin m) ι ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ covariance (fun ω ↦ U ω i - ∑ a, A i a * V ω a)
    (fun ω ↦ U ω j - ∑ a, A j a * V ω a) μ

/-- The infimum of generalized prediction-error variance:
`sInf (Set.range (fun A : Matrix (Fin m) ι ℝ ↦ det Cov_μ(U - A V)))`,
where `Cov_μ(U - A V) = predictionErrorCovariance μ U V A`.
For square-integrable vectors under a probability measure, this equals the infimum
over affine predictors `b + A V`, since covariance ignores the intercept.

Remark (not proved here): for such finite-dimensional vectors, least squares attains
this infimum, including when the history distribution is singular. -/
noncomputable def minimumLinearPredictionDet {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {m : ℕ} (μ : Measure Ω) (U : Ω → Fin m → ℝ)
    (V : Ω → ι → ℝ) : ℝ :=
  sInf (Set.range fun A : Matrix (Fin m) ι ℝ ↦ (predictionErrorCovariance μ U V A).det)

/-- Geweke's linear Granger-causality statistic from source history `W` to target
`U`, conditional on target history `V`:
`log (minimumLinearPredictionDet μ U V /
  minimumLinearPredictionDet μ U (fun ω ↦ Sum.elim (V ω) (W ω)))`.
The numerator uses target history alone; the denominator uses both histories,
indexed by `ι ⊕ κ`. The logarithm is natural. -/
noncomputable def gewekeGrangerCausality {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {m : ℕ} (μ : Measure Ω) (U : Ω → Fin m → ℝ)
    (V : Ω → ι → ℝ) (W : Ω → κ → ℝ) : ℝ :=
  Real.log (minimumLinearPredictionDet μ U V /
    minimumLinearPredictionDet μ U (fun ω ↦ Sum.elim (V ω) (W ω)))

/-- **Barnett–Barrett–Seth equivalence.** For a jointly stationary multivariate Gaussian
process `(X_t, Y_t)`, differential transfer entropy in nats from `Y` to `X` at the independent
finite lag orders `(k, ℓ)` is exactly one half of Geweke's linear Granger-causality statistic.
Both conditional covariance matrices of `X_t`, given the target past alone and given both
pasts, are strictly positive definite almost surely. The histories may have singular laws.

The determinant given both pasts is strictly positive and at most the determinant given
the target past alone, almost surely. Geweke's linear Granger-causality statistic is nonnegative.

The target and source have arbitrary positive finite dimensions. Joint Gaussianity means
every finite-dimensional distribution of the paired process is Gaussian. Joint stationarity
is equality of all finite-dimensional laws under every integer time shift. A.e. measurability
is included in `IsGaussianProcess` and `IdentDistrib`. The histories contain precisely
the observations at `t - 1, …, t - k` and `t - 1, …, t - ℓ`, respectively; either
history may be empty. The Granger statistic is defined by infima of prediction-error
covariance determinants, which also allow affine intercepts since covariance ignores them.
The asserted identity uses the conditional-KL definition of differential transfer entropy
with direction full ‖ restricted.

The imported finite-law `InformationTheory.transferEntropy` and
`InformationTheory.finiteConditionalMutualInformation` use bits; the differential quantity
here uses regular conditional laws and the natural logarithm.

Sources: L. Barnett, A. B. Barrett and A. K. Seth, "Granger causality and transfer entropy are
equivalent for Gaussian variables", Physical Review Letters 103 (2009), 238701,
Eqs. (8)–(13), especially `F = 2 T` in Eq. (13), doi:10.1103/PhysRevLett.103.238701.
J. Geweke, "Measurement of linear dependence and feedback between multiple time series",
Journal of the American Statistical Association 77 (1982), 304–313, Section 2,
doi:10.1080/01621459.1982.10477803. -/
theorem_wanted transferEntropy_eq_half_grangerCausality
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (X : ℤ → Ω → Fin m → ℝ) (Y : ℤ → Ω → Fin n → ℝ)
    (hGaussian : IsGaussianProcess (fun t ω ↦ (X t ω, Y t ω)) μ)
    (hStationary : ∀ (s : ℤ) (I : Finset ℤ),
      IdentDistrib (fun ω ↦ I.restrict (fun t ↦ (X (t + s) ω, Y (t + s) ω)))
        (fun ω ↦ I.restrict (fun t ↦ (X t ω, Y t ω))) μ μ)
    (k ℓ : ℕ) (t : ℤ)
    (hTargetPast : ∀ᵐ ω ∂μ,
      (pastConditionalCovariance μ (X t) (lagHistory X k t) (lagHistory X k t ω)).PosDef)
    (hBothPasts : ∀ᵐ ω ∂μ,
      (pastConditionalCovariance μ (X t)
        (fun a ↦ (lagHistory X k t a, lagHistory Y ℓ t a))
        (lagHistory X k t ω, lagHistory Y ℓ t ω)).PosDef) :
    (differentialTransferEntropy μ (X t) (lagHistory X k t) (lagHistory Y ℓ t) =
      (1 / 2 : ℝ) * gewekeGrangerCausality μ (X t) (lagHistory X k t) (lagHistory Y ℓ t)) ∧
    (∀ᵐ ω ∂μ,
      0 < (pastConditionalCovariance μ (X t)
        (fun a ↦ (lagHistory X k t a, lagHistory Y ℓ t a))
        (lagHistory X k t ω, lagHistory Y ℓ t ω)).det ∧
      (pastConditionalCovariance μ (X t)
        (fun a ↦ (lagHistory X k t a, lagHistory Y ℓ t a))
        (lagHistory X k t ω, lagHistory Y ℓ t ω)).det ≤
      (pastConditionalCovariance μ (X t) (lagHistory X k t)
        (lagHistory X k t ω)).det) ∧
    0 ≤ gewekeGrangerCausality μ (X t) (lagHistory X k t) (lagHistory Y ℓ t)

end InformationTheory.GaussianGranger
