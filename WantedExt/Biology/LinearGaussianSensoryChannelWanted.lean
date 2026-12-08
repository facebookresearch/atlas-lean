/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.GaussianChannelLogDet
public import MathlibExt.Probability.Geometry.IsotropicConstant

/-! # Mutual information of a linear Gaussian sensory channel -/

@[expose] public section

namespace WantedExt.Biology.LinearGaussianSensoryChannelWanted

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

open MathlibExt.Probability.IsotropicConstant (differentialEntropy)

/-- A linear sensory filter `Y = K (S + ηin) + ηout` with mutually independent centered
Gaussian stimulus, input noise and output noise has total covariance
`SigmaY = K (SigmaS + SigmaIn) Kᵀ + SigmaOut` and conditional covariance
`R = K SigmaIn Kᵀ + SigmaOut`. Both are symmetric positive definite, and
`I(S; Y) = h(Y) - h(Y | S) = log (det SigmaY / det R) / 2` in nats.

The dimensions `d` and `m` are arbitrary natural numbers; vectors use `Fin d` and `Fin m`.
The stimulus and input-noise covariances may be singular; only `SigmaOut` is positive definite.
All random vectors are measurable on one probability space. Mutual independence is encoded
by independence of the two noises and independence of `S` from their joint pair.
Conditional laws and their covariances are asserted almost everywhere under the law of `S`.
Differential entropy uses the existing Lebesgue-density integral in nats; conditional entropy
is its integral over the stimulus law. Absolute continuity and integrability of density times
log density are conclusions. The repository's
`measureMutualInformation` is in bits; multiplication by `log 2` converts it to nats, and its
finiteness is asserted before using `toReal`.

This is the Gaussian-input linear Gaussian channel formula from
`MathlibExt.InformationTheory.GaussianChannelLogDet`, applied to the effective noise
`Z = K ηin + ηout`.

Sources: T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley,
2006, Chapter 9, https://doi.org/10.1002/047174882X;
J. J. Atick and A. N. Redlich, "Towards a theory of early visual processing",
*Neural Computation* 2(3) (1990), 308–320, https://doi.org/10.1162/neco.1990.2.3.308. -/
public theorem_wanted mutualInformation_linearGaussianSensoryChannel
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d m : ℕ) (K : Matrix (Fin m) (Fin d) ℝ)
    (SigmaS SigmaIn : Matrix (Fin d) (Fin d) ℝ) (SigmaOut : Matrix (Fin m) (Fin m) ℝ)
    (hSigmaS : SigmaS.PosSemidef) (hSigmaIn : SigmaIn.PosSemidef) (hSigmaOut : SigmaOut.PosDef)
    (S ηin : Ω → EuclideanSpace ℝ (Fin d)) (ηout : Ω → EuclideanSpace ℝ (Fin m))
    (hS : Measurable S) (hηin : Measurable ηin) (hηout : Measurable ηout)
    (hSlaw : μ.map S = multivariateGaussian 0 SigmaS)
    (hηinlaw : μ.map ηin = multivariateGaussian 0 SigmaIn)
    (hηoutlaw : μ.map ηout = multivariateGaussian 0 SigmaOut)
    (hnoise : IndepFun ηin ηout μ)
    (hind : IndepFun S (fun ω => (ηin ω, ηout ω)) μ) :
    let Z := fun ω => toEuclideanLin K (ηin ω) + ηout ω
    let Y := fun ω => toEuclideanLin K (S ω + ηin ω) + ηout ω
    let SigmaY := K * (SigmaS + SigmaIn) * Kᵀ + SigmaOut
    let R := K * SigmaIn * Kᵀ + SigmaOut
    let Q := condDistrib Y S μ
    let J : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
      ⟨μ.map (fun ω => (S ω, Y ω)), inferInstance⟩
    let I := InformationTheory.measureMutualInformation J
    let pY := fun y => ((μ.map Y).rnDeriv volume y).toReal
    let pYS := fun s y => ((Q s).rnDeriv volume y).toReal
    let hY := differentialEntropy pY
    let hYS := ∫ s, differentialEntropy (pYS s) ∂μ.map S
    (∀ ω, Y ω = toEuclideanLin K (S ω) + Z ω) ∧
    IndepFun S Z μ ∧
    μ.map Z = multivariateGaussian 0 R ∧
    μ.map Y = multivariateGaussian 0 SigmaY ∧
    (∀ i j, cov[fun ω => Y ω i, fun ω => Y ω j; μ] = SigmaY i j) ∧
    (Q =ᵐ[μ.map S] fun s => multivariateGaussian (toEuclideanLin K s) R) ∧
    (∀ᵐ s ∂μ.map S, ∀ i j,
      cov[fun y => y i, fun y => y j; Q s] = R i j) ∧
    SigmaY.PosDef ∧ R.PosDef ∧
    0 < SigmaY.det ∧ 0 < R.det ∧
    μ.map Y ≪ (volume : Measure (EuclideanSpace ℝ (Fin m))) ∧
    Integrable (fun y => pY y * Real.log (pY y)) volume ∧
    (∀ᵐ s ∂μ.map S, Q s ≪ (volume : Measure (EuclideanSpace ℝ (Fin m))) ∧
      Integrable (fun y => pYS s y * Real.log (pYS s y)) volume) ∧
    Integrable (fun s => differentialEntropy (pYS s)) (μ.map S) ∧
    hY = ((m : ℝ) * Real.log (2 * Real.pi * Real.exp 1) +
      Real.log SigmaY.det) / 2 ∧
    hYS = ((m : ℝ) * Real.log (2 * Real.pi * Real.exp 1) +
      Real.log R.det) / 2 ∧
    I ≠ ∞ ∧
    ENNReal.ofReal (Real.log 2) * I = ENNReal.ofReal (Real.log (SigmaY.det / R.det) / 2) ∧
    Real.log 2 * I.toReal = hY - hYS ∧
    hY - hYS = Real.log (SigmaY.det / R.det) / 2

end WantedExt.Biology.LinearGaussianSensoryChannelWanted
