/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.NegativeGREML.Sign
public import Domains.Biology.StatisticalGenetics.NegativeGREML.Spectrum

/-! # Asymptotic negative GREML and Haseman–Elston estimates -/

open Domains.Biology.StatisticalGenetics.NegativeGREML
open Filter MeasureTheory Set
open scoped ENNReal Topology

@[expose] public section

namespace WantedExt.Biology.NegativeGREML

/-- For the normalized, nondegenerate spectral arrays of Proposition 1 and decreasing
true spectral variances, the signed GREML estimate exceeds `-δ` with probability
vanishing in the sample size. This is an upper bound in probability, not convergence
to a single negative value. It applies to a (measurable) selection of almost-sure
likelihood maxima in the signed covariance family.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, Proposition 1, (8)–(12) and Appendix A](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The zero-residual boundary is interpreted via total variance. The score near zero
is the uncancelled Appendix A covariance, not the vanishing factor in equation (4). -/
theorem_wanted greml_negative_separation (S : Spectrum) (f : ℝ → ℝ)
    (hS : Eligible S) (hf : VarianceLaw S f)
    (fit : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ × ℝ)
    (hmeas : ∀ n, AEMeasurable (fit n) (sampleLaw S f n))
    (hfit : ∀ n, ∀ᵐ z ∂sampleLaw S f n, IsFit (S.eigen n) z (fit n z)) :
    let δ := separation (decline S f) (lowerSpread S) (upperMoment S) (f 0) (maxLimit S).toReal
    0 < δ ∧ Tendsto (fun n => sampleLaw S f n {z | -δ < (fit n z).2}) atTop (𝓝 0)

/-- The diagonal-inclusive Haseman–Elston slope is strictly below the stated
negative cutoff with probability tending to one. The hypotheses apply in particular
to the normalizable repulsion variance above the repulsion threshold.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, Appendix B and covariance bound (A3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The proof route bounds the population covariance per unit spectral variance before
adding the sampling error. It does not require the printed convergence of the HE
denominator to `C₃-1`, since `C₃` is only a limsup. -/
theorem_wanted he_negative_separation (S : Spectrum) (f : ℝ → ℝ)
    (hS : Eligible S) (hf : VarianceLaw S f) :
    Tendsto (fun n => sampleLaw S f n {z |
      heSlope (S.eigen n) z < -decline S f * lowerSpread S / upperMoment S}) atTop (𝓝 1)

end WantedExt.Biology.NegativeGREML
