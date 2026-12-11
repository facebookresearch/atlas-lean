/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # Canonical joint-normal statistics at information times -/

namespace ProbabilityTheory

open MeasureTheory

/-- **Canonical joint-normal information-time test statistics.** Let `K ≥ 1` and let the
Fisher information levels `I` be strictly increasing from a positive first level to a
last level at most `Imax`. The information fractions `t k = I k / Imax` are strictly
increasing in `(0, 1]`. Set `η = θ * √Imax` for the treatment effect `θ`.

The canonical law holds for `Z : Ω → Fin K → ℝ` precisely when `Z` is jointly Gaussian
under `P`, the mean of `Z k` is `θ * √(I k) = η * √(t k)`, and for `j ≤ k` the covariance
is `√(I j / I k) = √(t j / t k)`. This includes the unit variances on the diagonal.
Equivalently, on the Brownian scale `B k = √(t k) * Z k`, the consecutive increments
are independent Gaussian random variables, with the first increment taken from zero.
The mean of `B k` is `η * t k` and the covariance of `B j, B k` for `j ≤ k` is `t j`.
The independent-increments form is an equivalent characterization, not an extra premise.

Source: C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to
Clinical Trials* (2000), Chapter 3, <https://doi.org/10.1201/9780367805326>, for the canonical
joint distribution, as reported in C. Jennison, *Group Sequential Designs and Sample Size
Re-estimation* (2024), slides 10–11,
<https://people.bath.ac.uk/mascj/talks_2024/ECRAID-slides-cj.pdf>. These slides state the
`Z`-scale moments and the independent-increments property on the score scale `√(I k) * Z k`.
The source does not prove the full two-way characterization at the normalized times `t k`
with the explicit first increment from zero. -/
public def_wanted canonicalJointNormalInformationTime {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (K : ℕ) (hK : 0 < K)
    (I : Fin K → ℝ) (Imax : ℝ) (hFirst : 0 < I ⟨0, hK⟩) (hI : StrictMono I)
    (hLast : I ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ ≤ Imax) (θ : ℝ)
    (Z : Ω → Fin K → ℝ) :
    let t : Fin K → ℝ := fun k => I k / Imax
    let η : ℝ := θ * Real.sqrt Imax
    let B : Fin K → Ω → ℝ := fun k ω => Real.sqrt (t k) * Z ω k
    let Δ : Fin K → Ω → ℝ := fun k ω =>
      B k ω - if h : k.val = 0 then 0 else B ⟨k.val - 1, by omega⟩ ω
    { canonical : Prop //
      StrictMono t ∧ (∀ k, t k ∈ Set.Ioc (0 : ℝ) 1) ∧
      (canonical ↔ HasGaussianLaw Z P ∧
        (∀ k, (∫ ω, Z ω k ∂P) = θ * Real.sqrt (I k) ∧
          (∫ ω, Z ω k ∂P) = η * Real.sqrt (t k)) ∧
        ∀ j k, j ≤ k →
          covariance (fun ω => Z ω j) (fun ω => Z ω k) P = Real.sqrt (I j / I k) ∧
          covariance (fun ω => Z ω j) (fun ω => Z ω k) P = Real.sqrt (t j / t k)) ∧
      (canonical ↔ (∀ k, HasGaussianLaw (Δ k) P) ∧ iIndepFun Δ P ∧
        (∀ k, (∫ ω, B k ω ∂P) = η * t k) ∧
        ∀ j k, j ≤ k → covariance (B j) (B k) P = t j) }

end ProbabilityTheory
