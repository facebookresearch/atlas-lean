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

/-- **Lagged target history.** For a process $X$ with values in $\mathbb{R}^m$, the history
of length $k$ at time $t$ is the family of all coordinates of the $k$ observations strictly
before $t$, newest first: its entry at $(a, i)$, for $0 \le a < k$ and a coordinate $i$, is
$X_{t-a-1}(\omega)_i$. For $k = 0$ the history is empty. -/
def lagHistory {Ω : Type*} {m : ℕ} (X : ℤ → Ω → Fin m → ℝ) (k : ℕ) (t : ℤ)
    (ω : Ω) : (Fin k × Fin m) → ℝ :=
  fun j ↦ X (t - (j.1.val : ℤ) - 1) ω j.2

/-- **Differential transfer entropy.** The differential transfer entropy from a source
history $W$ to a target $U$, given a target history $V$, is, in nats,
$$\int D_{\mathrm{KL}}\big(\kappa_{\mathrm{full}}(v, w) \,\big\|\, \kappa_{\mathrm{rest}}(v)\big)
\, dP_{(V, W)}(v, w),$$
where $\kappa_{\mathrm{full}}$ is the regular conditional law of $U$ given $(V, W)$,
$\kappa_{\mathrm{rest}}$ is the regular conditional law of $U$ given $V$, and $P_{(V, W)}$ is
the joint law of the two histories. The Kullback–Leibler divergence is taken in the direction
full against restricted, with the natural logarithm.

The definition is total and real-valued: a point where the divergence is infinite contributes
$0$, and the integral of a non-integrable integrand is $0$. -/
noncomputable def differentialTransferEntropy {Ω β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] {m : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → Fin m → ℝ) (V : Ω → β) (W : Ω → γ) : ℝ :=
  ∫ past : β × γ,
    (klDiv (condDistrib U (fun a ↦ (V a, W a)) μ past)
      (condDistrib U V μ past.1)).toReal ∂(μ.map (fun a ↦ (V a, W a)))

/-- **Conditional covariance given the past.** For a history value $v$, the $m \times m$
matrix whose $(i, j)$ entry is the covariance of the coordinates $x_i$ and $x_j$ under the
regular conditional law of $U$ given $V = v$. When that kernel is a genuine conditional law,
this is the covariance matrix of $U$ given $V = v$, for almost every $v$ under the law
of $V$. -/
noncomputable def pastConditionalCovariance {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → Fin m → ℝ) (V : Ω → β) (v : β) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ covariance (fun x : Fin m → ℝ ↦ x i) (fun x ↦ x j)
    (condDistrib U V μ v)

/-- **Prediction-error covariance.** For a coefficient matrix $A$, the covariance matrix
$\operatorname{Cov}_\mu(U - AV)$ of the error $U - AV$ of the linear predictor $AV$: its
$(i, j)$ entry is
$$\operatorname{Cov}_\mu\Big(U_i - \sum_a A_{ia} V_a,\ U_j - \sum_a A_{ja} V_a\Big),$$
with both coordinates evaluated at the same sample. -/
noncomputable def predictionErrorCovariance {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {m : ℕ} (μ : Measure Ω) (U : Ω → Fin m → ℝ) (V : Ω → ι → ℝ)
    (A : Matrix (Fin m) ι ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ covariance (fun ω ↦ U ω i - ∑ a, A i a * V ω a)
    (fun ω ↦ U ω j - ∑ a, A j a * V ω a) μ

/-- **Minimal generalized prediction-error variance.** The infimum, over all coefficient
matrices $A$, of $\det \operatorname{Cov}_\mu(U - AV)$, the determinant of the
prediction-error covariance of the linear predictor $AV$. -/
noncomputable def minimumLinearPredictionDet {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {m : ℕ} (μ : Measure Ω) (U : Ω → Fin m → ℝ)
    (V : Ω → ι → ℝ) : ℝ :=
  sInf (Set.range fun A : Matrix (Fin m) ι ℝ ↦ (predictionErrorCovariance μ U V A).det)

/-- **Geweke's linear Granger causality.** The statistic from a source history $W$ to a
target $U$, conditional on a target history $V$, is
$$\log \frac{\inf_A \det \operatorname{Cov}_\mu(U - AV)}
{\inf_B \det \operatorname{Cov}_\mu\big(U - B\,(V, W)\big)},$$
with the natural logarithm. The numerator predicts $U$ linearly from the target history
alone; the denominator predicts it from both histories, stacked into one vector. -/
noncomputable def gewekeGrangerCausality {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {m : ℕ} (μ : Measure Ω) (U : Ω → Fin m → ℝ)
    (V : Ω → ι → ℝ) (W : Ω → κ → ℝ) : ℝ :=
  Real.log (minimumLinearPredictionDet μ U V /
    minimumLinearPredictionDet μ U (fun ω ↦ Sum.elim (V ω) (W ω)))

/-- **Barnett–Barrett–Seth equivalence.** For a jointly stationary multivariate Gaussian
process $(X_t, Y_t)$, differential transfer entropy in nats from $Y$ to $X$ at the independent
finite lag orders $(k, \ell)$ is exactly one half of Geweke's linear Granger-causality statistic.
Assume that both conditional covariance matrices of $X_t$, given the target past alone and
given both pasts, are strictly positive definite almost surely. The histories may have
singular laws.

The determinant given both pasts is strictly positive and at most the determinant given
the target past alone, almost surely. Geweke's linear Granger-causality statistic is nonnegative.

The target and source have arbitrary positive finite dimensions. Joint Gaussianity means
every finite-dimensional distribution of the paired process is Gaussian. Joint stationarity
is equality of all finite-dimensional laws under every integer time shift. Almost-everywhere
measurability is part of the Gaussian-process and equal-distribution hypotheses. The histories
contain precisely the observations at times $t-1, \dots, t-k$ and $t-1, \dots, t-\ell$,
respectively; either
history may be empty. The Granger statistic is defined by infima of prediction-error
covariance determinants.
The asserted identity uses the conditional-KL definition of differential transfer entropy
with direction full ‖ restricted.

The finite-law transfer entropy and conditional mutual information of the imported
transfer-entropy module use bits; the differential quantity here uses regular conditional
laws and the natural logarithm.

Sources: L. Barnett, A. B. Barrett and A. K. Seth, "Granger causality and transfer entropy are
equivalent for Gaussian variables", Physical Review Letters 103 (2009), 238701,
Eqs. (8)–(13), especially $F = 2T$ in Eq. (13), doi:10.1103/PhysRevLett.103.238701.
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
