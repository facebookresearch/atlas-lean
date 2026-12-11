/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import MathlibExt.Probability.Statistics.MultipleTesting.CanonicalJointNormalInformationTime

/-! # The independent-increments characterization at information times -/

namespace ProbabilityTheory

open MeasureTheory

/-- **Independent-increments characterization of the canonical joint normal law.** For positive
strictly increasing information levels ending at or below `Imax`, the fractions `t k = I k / Imax`
are strictly increasing in `(0, 1]`. With `η = θ * √Imax` and `B k = √(t k) * Z k`, the canonical
law holds if and only if the consecutive increments of `B`, with the first taken from zero,
are jointly independent and each is Gaussian, with `B k` having mean `η * t k` and with
covariance `t j` between `B j` and `B k` for `j ≤ k`.

Source: C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to
Clinical Trials* (2000), Chapter 3, <https://doi.org/10.1201/9780367805326>, as reported in
C. Jennison, *Group Sequential Designs and Sample Size Re-estimation* (2024), slides 10–11,
<https://people.bath.ac.uk/mascj/talks_2024/ECRAID-slides-cj.pdf>. The slides state the
independent-increments property on the score scale `√(I k) * Z k`. The source does not prove
this full two-way characterization at the normalized times `t k` with the explicit first
increment from zero. -/
public theorem_wanted canonicalJointNormalInformationTime_iff_independentIncrements
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : ℕ) (hK : 0 < K)
    (I : Fin K → ℝ) (Imax : ℝ) (hFirst : 0 < I ⟨0, hK⟩) (hI : StrictMono I)
    (hLast : I ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ ≤ Imax) (θ : ℝ)
    (Z : Ω → Fin K → ℝ) :
    let t : Fin K → ℝ := fun k => I k / Imax
    let η : ℝ := θ * Real.sqrt Imax
    let B : Fin K → Ω → ℝ := fun k ω => Real.sqrt (t k) * Z ω k
    let Δ : Fin K → Ω → ℝ := fun k ω =>
      B k ω - if h : k.val = 0 then 0 else B ⟨k.val - 1, by omega⟩ ω
    StrictMono t ∧ (∀ k, t k ∈ Set.Ioc (0 : ℝ) 1) ∧
      (canonicalJointNormalInformationTime P K hK I Imax hFirst hI hLast θ Z ↔
        (∀ k, HasGaussianLaw (Δ k) P) ∧ iIndepFun Δ P ∧
          (∀ k, (∫ ω, B k ω ∂P) = η * t k) ∧
          ∀ j k, j ≤ k → covariance (B j) (B k) P = t j)

end ProbabilityTheory
