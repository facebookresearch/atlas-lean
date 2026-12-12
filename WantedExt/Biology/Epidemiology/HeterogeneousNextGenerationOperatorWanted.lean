/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationOperator
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Dominant growth for a heterogeneous next-generation operator

This file states the dominant-eigenvalue and real-time exponential-growth results for the
next-generation operator of a heterogeneous population. It reuses `generationGrowth` for the
basic reproduction ratio and `IsPositive` for positivity of real `L¹` operators.

## References

* O. Diekmann, J. A. P. Heesterbeek and J. A. J. Metz, *On the definition and the computation of
  the basic reproduction ratio R₀ in models for infectious diseases in heterogeneous populations*,
  Journal of Mathematical Biology 28 (1990), 365–382, Section 2, Eqs. (2.1)–(2.5).
* H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer, 1974, for the
  Krein–Rutman and spectral-decomposition results used by the source.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.HeterogeneousNextGenerationOperatorWanted

open Filter MeasureTheory Set Topology
open WantedExt.Biology.Epidemiology.NextGenerationOperatorWanted

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A lower endpoint `λ* ∈ [-∞, 0)` for the exponentially discounted operators `Kλ`.

Source: Diekmann, Heesterbeek and Metz (1990), discussion after Eq. (2.5); the explicit endpoint
and limit hypotheses are the standard conditions stated on the planned ATLAS page. -/
inductive GrowthLowerEndpoint where
  /-- The family is defined for every real parameter. -/
  | negInfinity
  /-- The family is defined strictly to the right of this finite endpoint. -/
  | finite (value : ℝ)

namespace GrowthLowerEndpoint

/-- The real parameters strictly above a lower endpoint, with every real number above `-∞`.

Source: this packages the interval `(λ*, ∞)` from the real-time growth statement following
Diekmann, Heesterbeek and Metz (1990), Eq. (2.5). -/
def domain : GrowthLowerEndpoint → Set ℝ
  | negInfinity => Set.univ
  | finite a => Set.Ioi a

/-- The filter for approaching the lower endpoint from the right; at `-∞` this is `atBot`.

Source: this packages the limit `λ ↓ λ*` from the real-time growth statement following
Diekmann, Heesterbeek and Metz (1990), Eq. (2.5). -/
def atRight : GrowthLowerEndpoint → Filter ℝ
  | negInfinity => atBot
  | finite a => nhdsWithin a (Set.Ioi a)

/-- The assertion that the lower endpoint lies in `[-∞, 0)`.

Source: the real-time growth hypotheses following Diekmann, Heesterbeek and Metz (1990),
Eq. (2.5), as stated explicitly on the planned ATLAS page. -/
def IsNegative : GrowthLowerEndpoint → Prop
  | negInfinity => True
  | finite a => a < 0

end GrowthLowerEndpoint

/-- Embed a real `L¹` infective distribution into complex `L¹` pointwise.

Source: this is the standard complexification map used to express the spectral convention in
Diekmann, Heesterbeek and Metz (1990), Eq. (2.2). -/
noncomputable def complexifyLp (φ : Lp ℝ 1 μ) : Lp ℂ 1 μ :=
  (@RCLike.ofRealCLM ℂ _).compLp φ

/-- A complex-linear operator agrees with a real operator on complexified real distributions.
Complex linearity then fixes its action on the complexification of `L¹`.

Source: this formalizes the source's convention that `R₀` is the spectral radius of the
complexification of the real next-generation operator; Diekmann, Heesterbeek and Metz (1990),
Eq. (2.2). -/
def IsComplexification (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (Kc : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) : Prop :=
  ∀ φ : Lp ℝ 1 μ, Kc (complexifyLp φ) = complexifyLp (K φ)

/-- The dominant complex spectral value is algebraically simple and strictly separated in modulus
from every other spectral value.

Source: the hypothesis for the asymptotic formula (2.3) in Diekmann, Heesterbeek and Metz (1990),
made explicit on the planned ATLAS page. -/
def HasSimpleDominantSpectrum (Kc : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) (r : ℝ) : Prop :=
  Module.finrank ℂ (Module.End.maxGenEigenspace Kc.toLinearMap (r : ℂ)) = 1 ∧
    ∀ z ∈ spectrum ℂ Kc, z ≠ (r : ℂ) → ‖z‖ < r

/-- `P` is the rank-one spectral projection of `Kc` at the eigenvalue `r`, onto the span of `v`.

Source: the spectral projection `P` in the asymptotic formula (2.3) and its spectral-decomposition
explanation on the planned ATLAS page, following Diekmann, Heesterbeek and Metz (1990). -/
def IsRankOneSpectralProjection (Kc : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) (r : ℝ)
    (v : Lp ℂ 1 μ) (P : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) : Prop :=
  P * P = P ∧ P v = v ∧ P.toLinearMap.range = Submodule.span ℂ {v} ∧
    Kc * P = (r : ℂ) • P ∧ P * Kc = (r : ℂ) • P

/-- **Dominant eigenvalue and real-time growth for a heterogeneous population.**

Let `K` be a bounded positive next-generation operator on real `L¹`, and let `Kc` be its compact
complexification. If `K` is compact and `R₀ = generationGrowth K` is positive, then `R₀` is an
eigenvalue with a nonnegative nonzero eigenfunction. If this eigenvalue is algebraically simple and
every other point of the complex spectrum has modulus less than `R₀`, normalized iterates converge
to the rank-one spectral projection onto that eigenfunction.

Let `Kλ` be the exponentially discounted family from Eq. (2.5), with `K₀ = K`. Suppose the family
is positive and compact on `(λ*, ∞)`, its reproduction ratio is continuous and strictly decreasing,
and its limiting values are below one at `+∞` and above one as `λ ↓ λ*`, where
`λ* ∈ [-∞, 0)`. Then there is a unique `λd > λ*` with `generationGrowth (Kλ λd) = 1`; it has a
nonnegative nonzero eigenfunction with eigenvalue one, and its sign is determined by `R₀ - 1`.
Thus `exp (λd t)` times this eigenfunction is the exponential mode of the real-time renewal
equation (2.4).

The positivity and compactness hypotheses encode the nonnegative kernel
`S(ξ) ∫₀^∞ A(τ,ξ,η) dτ` from Eq. (2.1) and its exponentially weighted version
`S(ξ) ∫₀^∞ A(τ,ξ,η) exp (-λτ) dτ` from Eq. (2.5). The zero kernel is allowed, but it cannot satisfy
the crossing hypotheses.

Source: Diekmann, Heesterbeek and Metz (1990), Section 2, Eqs. (2.1)–(2.5), with the
Krein–Rutman, spectral-gap, continuity, strict-monotonicity and endpoint assumptions stated
explicitly as on the planned ATLAS page. -/
public theorem_wanted dominantEigenvalue_and_realTimeGrowth
    (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (Kc : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ)
    (hKc : IsComplexification K Kc) (hpos : IsPositive K)
    (hcompact : IsCompactOperator K)
    (Klambda : ℝ → Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (lambdaStar : GrowthLowerEndpoint)
    (hlambdaStar : lambdaStar.IsNegative) (hKzero : Klambda 0 = K) :
    (0 < generationGrowth K →
      ∃ phid : Lp ℝ 1 μ, 0 ≤ phid ∧ phid ≠ 0 ∧
        K phid = generationGrowth K • phid ∧
        (HasSimpleDominantSpectrum Kc (generationGrowth K) →
          ∃ P : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ,
            IsRankOneSpectralProjection Kc (generationGrowth K) (complexifyLp phid) P ∧
            ∀ psi : Lp ℂ 1 μ,
              Tendsto (fun m : ℕ => (((generationGrowth K : ℂ)⁻¹) ^ m) • (Kc ^ m) psi)
                atTop (𝓝 (P psi)))) ∧
    ((∀ lambda ∈ lambdaStar.domain,
        IsPositive (Klambda lambda) ∧ IsCompactOperator (Klambda lambda)) →
      ContinuousOn (fun lambda => generationGrowth (Klambda lambda)) lambdaStar.domain →
      StrictAntiOn (fun lambda => generationGrowth (Klambda lambda)) lambdaStar.domain →
      (∃ rPlus : ℝ,
        Tendsto (fun lambda => generationGrowth (Klambda lambda)) atTop (𝓝 rPlus) ∧ rPlus < 1) →
      (∃ rStar : ℝ,
        Tendsto (fun lambda => generationGrowth (Klambda lambda)) lambdaStar.atRight (𝓝 rStar) ∧
          1 < rStar) →
      ∃ lambdaD : ℝ, lambdaD ∈ lambdaStar.domain ∧ generationGrowth (Klambda lambdaD) = 1 ∧
        (∀ lambda ∈ lambdaStar.domain, generationGrowth (Klambda lambda) = 1 → lambda = lambdaD) ∧
        (∃ psi : Lp ℝ 1 μ, 0 ≤ psi ∧ psi ≠ 0 ∧ Klambda lambdaD psi = psi) ∧
        (0 < lambdaD ↔ 1 < generationGrowth K) ∧
        (lambdaD < 0 ↔ generationGrowth K < 1))

end WantedExt.Biology.Epidemiology.HeterogeneousNextGenerationOperatorWanted
