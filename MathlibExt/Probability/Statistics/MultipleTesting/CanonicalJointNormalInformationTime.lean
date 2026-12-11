/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Covariance

/-! # The canonical joint normal law at information times -/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory

/-- **Canonical joint-normal information-time test statistics.** Let `K ≥ 1` and let the
Fisher information levels `I` be strictly increasing from a positive first level to a
last level at most `Imax`. Write `t k = I k / Imax` and `η = θ * √Imax` for the
information fractions and the drift corresponding to the treatment effect `θ`.

The vector `Z` has the canonical law under `P` if it is jointly Gaussian with mean
`θ * √(I k) = η * √(t k)` in coordinate `k` and covariance
`√(I j / I k) = √(t j / t k)` for `j ≤ k`, including the unit variances at `j = k`.
The schedule hypotheses `_hFirst`, `_hI`, and `_hLast` delimit the model; the predicate
does not use their proofs to evaluate its moment expressions.

Source: C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to
Clinical Trials* (2000), Chapter 3, <https://doi.org/10.1201/9780367805326>, as reported in
C. Jennison, *Group Sequential Designs and Sample Size Re-estimation* (2024), slide 10,
<https://people.bath.ac.uk/mascj/talks_2024/ECRAID-slides-cj.pdf>, for the joint Gaussian
law and the moments in the original information levels. The equal expressions in terms
of `t` and `η` give the page's normalized parametrization. -/
def canonicalJointNormalInformationTime {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (K : ℕ) (hK : 0 < K)
    (I : Fin K → ℝ) (Imax : ℝ) (_hFirst : 0 < I ⟨0, hK⟩) (_hI : StrictMono I)
    (_hLast : I ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ ≤ Imax) (θ : ℝ)
    (Z : Ω → Fin K → ℝ) : Prop :=
  let t : Fin K → ℝ := fun k => I k / Imax
  let η : ℝ := θ * Real.sqrt Imax
  HasGaussianLaw Z P ∧
    (∀ k, (∫ ω, Z ω k ∂P) = θ * Real.sqrt (I k) ∧
      (∫ ω, Z ω k ∂P) = η * Real.sqrt (t k)) ∧
    ∀ j k, j ≤ k →
      covariance (fun ω => Z ω j) (fun ω => Z ω k) P = Real.sqrt (I j / I k) ∧
      covariance (fun ω => Z ω j) (fun ω => Z ω k) P = Real.sqrt (t j / t k)

end ProbabilityTheory
