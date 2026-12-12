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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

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

/-- The real parameters strictly above a lower endpoint `λ* ∈ ℝ ∪ {-∞}`.

Source: this packages the interval `(λ*, ∞)` in the real-time growth statement following
Diekmann, Heesterbeek and Metz (1990), Eq. (2.5). -/
def growthDomain (lambdaStar : WithBot ℝ) : Set ℝ :=
  {lambda | lambdaStar < (lambda : WithBot ℝ)}

/-- The age-integrated infectivity from an individual of h-state `η` towards h-state `ξ`.

Source: Diekmann, Heesterbeek and Metz (1990), Eq. (2.1). -/
noncomputable def integratedInfectivity (A : ℝ → Ω → Ω → ℝ) (xi eta : Ω) : ℝ :=
  ∫ tau in Ioi (0 : ℝ), A tau xi eta ∂(volume : Measure ℝ)

/-- The exponentially discounted age-integrated infectivity at real growth rate `λ`.

Source: Diekmann, Heesterbeek and Metz (1990), Eq. (2.5). -/
noncomputable def discountedInfectivity (A : ℝ → Ω → Ω → ℝ) (lambda : ℝ)
    (xi eta : Ω) : ℝ :=
  ∫ tau in Ioi (0 : ℝ), A tau xi eta * Real.exp (-lambda * tau) ∂(volume : Measure ℝ)

/-- The next-generation action
`S(ξ) ∫ (∫₀^∞ A(τ,ξ,η) dτ) φ(η) dη` on an infective distribution `φ`.

Source: Diekmann, Heesterbeek and Metz (1990), Eq. (2.1). -/
noncomputable def nextGenerationAction (S : Ω → ℝ) (A : ℝ → Ω → Ω → ℝ)
    (phi : Lp ℝ 1 μ) (xi : Ω) : ℝ :=
  S xi * ∫ eta, integratedInfectivity A xi eta * phi eta ∂μ

/-- The discounted next-generation action
`S(ξ) ∫ (∫₀^∞ A(τ,ξ,η) exp(-λτ) dτ) φ(η) dη`.

Source: Diekmann, Heesterbeek and Metz (1990), Eq. (2.5). -/
noncomputable def discountedNextGenerationAction (S : Ω → ℝ) (A : ℝ → Ω → Ω → ℝ)
    (lambda : ℝ) (phi : Lp ℝ 1 μ) (xi : Ω) : ℝ :=
  S xi * ∫ eta, discountedInfectivity A lambda xi eta * phi eta ∂μ

/-- `K` is the bounded next-generation operator determined by the susceptible density `S` and
infectivity kernel `A`.

Source: Diekmann, Heesterbeek and Metz (1990), Eq. (2.1). -/
def RepresentsNextGenerationOperator (S : Ω → ℝ) (A : ℝ → Ω → Ω → ℝ)
    (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) : Prop :=
  ∀ phi : Lp ℝ 1 μ,
    ((K phi : Lp ℝ 1 μ) : Ω → ℝ) =ᵐ[μ] nextGenerationAction S A phi

/-- `Kλ` is the bounded exponentially discounted next-generation operator determined by `S`, `A`
and the real rate `λ`.

Source: Diekmann, Heesterbeek and Metz (1990), Eq. (2.5). -/
def RepresentsDiscountedOperator (S : Ω → ℝ) (A : ℝ → Ω → Ω → ℝ) (lambda : ℝ)
    (Klambda : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) : Prop :=
  ∀ phi : Lp ℝ 1 μ,
    ((Klambda phi : Lp ℝ 1 μ) : Ω → ℝ) =ᵐ[μ]
      discountedNextGenerationAction S A lambda phi

/-- The right-hand side of the linearized real-time renewal equation for incidence `i`.

Source: Diekmann, Heesterbeek and Metz (1990), Eq. (2.4). -/
noncomputable def renewalRightHandSide (μ : Measure Ω) (S : Ω → ℝ)
    (A : ℝ → Ω → Ω → ℝ) (i : ℝ → Ω → ℝ) (t : ℝ) (xi : Ω) : ℝ :=
  S xi * ∫ eta, (∫ tau in Ioi (0 : ℝ), A tau xi eta * i (t - tau) eta ∂(volume : Measure ℝ)) ∂μ

/-- Incidence `i` satisfies the linearized real-time renewal equation almost everywhere in h-state,
at every real time.

Source: Diekmann, Heesterbeek and Metz (1990), Eq. (2.4). -/
def IsRenewalSolution (μ : Measure Ω) (S : Ω → ℝ) (A : ℝ → Ω → Ω → ℝ)
    (i : ℝ → Ω → ℝ) : Prop :=
  ∀ t : ℝ, i t =ᵐ[μ] renewalRightHandSide μ S A i t

/-- Embed a real `L¹` infective distribution into complex `L¹` pointwise.

Source: this is the standard complexification map used to express the spectral convention in
Diekmann, Heesterbeek and Metz (1990), Eq. (2.2). -/
noncomputable def complexifyLp (phi : Lp ℝ 1 μ) : Lp ℂ 1 μ :=
  (@RCLike.ofRealCLM ℂ _).compLp phi

/-- A complex-linear operator agrees with a real operator on complexified real distributions.
Complex linearity then fixes its action on the complexification of `L¹`.

Source: this formalizes the source's convention that `R₀` is the spectral radius of the
complexification of the real next-generation operator; Diekmann, Heesterbeek and Metz (1990),
Eq. (2.2). -/
def IsComplexification (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (Kc : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) : Prop :=
  ∀ phi : Lp ℝ 1 μ, Kc (complexifyLp phi) = complexifyLp (K phi)

/-- The dominant complex spectral value is algebraically simple and strictly separated in modulus
from every other spectral value.

The 1990 source refers to minor technical conditions for its asymptotic formula; algebraic
simplicity and the strict spectral gap are made explicit here.

Sources: Diekmann, Heesterbeek and Metz (1990), formula (2.3); Schaefer (1974). -/
def HasSimpleDominantSpectrum (Kc : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) (r : ℝ) : Prop :=
  Module.finrank ℂ (Module.End.maxGenEigenspace Kc.toLinearMap (r : ℂ)) = 1 ∧
    ∀ z ∈ spectrum ℂ Kc, z ≠ (r : ℂ) → ‖z‖ < r

/-- `P` is the rank-one spectral projection of `Kc` at the eigenvalue `r`, onto the span of `v`.

Sources: Diekmann, Heesterbeek and Metz (1990), formula (2.3); Schaefer (1974), for the
spectral decomposition. -/
def IsRankOneSpectralProjection (Kc : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) (r : ℝ)
    (v : Lp ℂ 1 μ) (P : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) : Prop :=
  P * P = P ∧ P v = v ∧ P.toLinearMap.range = Submodule.span ℂ {v} ∧
    Kc * P = (r : ℂ) • P ∧ P * Kc = (r : ℂ) • P

/-- **Dominant eigenvalue and real-time growth for a heterogeneous population.**

Let nonnegative `S` and `A` determine the bounded next-generation operator `K` by Eq. (2.1), and
let `Kc` be its complexification. If `K` is compact and `R₀ = generationGrowth K` is positive, then
`R₀` is an eigenvalue with a nonnegative nonzero eigenfunction. If this eigenvalue is algebraically
simple and every other point of the complex spectrum has modulus less than `R₀`, normalized
iterates converge to the rank-one spectral projection onto that eigenfunction.

Let `Kλ` be the bounded exponentially discounted operator of Eq. (2.5). Suppose it is compact on
`(λ*, ∞)`, its reproduction ratio is continuous and strictly decreasing, its limit at `+∞` is below
one, and it takes a value above one near the lower endpoint (equivalently, its monotone lower-end
limit, possibly `+∞`, is above one), where `λ* ∈ [-∞, 0)`. Then there is a unique `λd > λ*` with
`generationGrowth (Kλ λd) = 1`; it has a nonnegative nonzero eigenfunction with eigenvalue one.
Moreover, `exp (λ t) ψ` solves the real-time renewal equation (2.4) exactly when `ψ` is an
eigenfunction of `Kλ` with eigenvalue one. In particular, `λd` gives such an exponential solution,
and its sign is determined by `R₀ - 1`.

The integrability hypothesis makes the age integrals finite almost everywhere. The continuous
linear maps themselves express the boundedness assumptions. The zero kernel is allowed, but it
cannot satisfy the crossing hypotheses.

The 1990 source refers to positivity arguments, minor technical conditions and monotonicity.
Compactness, algebraic simplicity, the strict spectral gap, continuity, strict monotonicity and the
endpoint hypotheses are made explicit here.

Sources: Diekmann, Heesterbeek and Metz (1990), Section 2, Eqs. (2.1)–(2.5); Schaefer (1974),
for the positive-operator spectral theory. -/
public theorem_wanted dominantEigenvalue_and_realTimeGrowth
    (S : Ω → ℝ) (A : ℝ → Ω → Ω → ℝ)
    (hSmeas : Measurable S)
    (hAmeas : Measurable fun p : ℝ × (Ω × Ω) => A p.1 p.2.1 p.2.2)
    (hSnonneg : ∀ xi, 0 ≤ S xi) (hAnonneg : ∀ tau xi eta, 0 ≤ A tau xi eta)
    (lambdaStar : WithBot ℝ) (hlambdaStar : lambdaStar < (0 : ℝ))
    (hAgeIntegrable : ∀ lambda ∈ growthDomain lambdaStar,
      ∀ᵐ xi ∂μ, ∀ᵐ eta ∂μ,
        IntegrableOn (fun tau => A tau xi eta * Real.exp (-lambda * tau))
          (Ioi (0 : ℝ)) (volume : Measure ℝ))
    (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (hK : RepresentsNextGenerationOperator S A K)
    (Kc : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) (hKc : IsComplexification K Kc)
    (hcompact : IsCompactOperator K)
    (Klambda : ℝ → Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hKlambda : ∀ lambda ∈ growthDomain lambdaStar,
      RepresentsDiscountedOperator S A lambda (Klambda lambda)) :
    IsPositive K ∧
    (0 < generationGrowth K →
      ∃ phid : Lp ℝ 1 μ, 0 ≤ phid ∧ phid ≠ 0 ∧
        K phid = generationGrowth K • phid ∧
        (HasSimpleDominantSpectrum Kc (generationGrowth K) →
          ∃ P : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ,
            IsRankOneSpectralProjection Kc (generationGrowth K) (complexifyLp phid) P ∧
            ∀ psi : Lp ℂ 1 μ,
              Tendsto (fun m : ℕ => (((generationGrowth K : ℂ)⁻¹) ^ m) • (Kc ^ m) psi)
                atTop (𝓝 (P psi)))) ∧
    ((∀ lambda ∈ growthDomain lambdaStar, IsCompactOperator (Klambda lambda)) →
      ContinuousOn (fun lambda => generationGrowth (Klambda lambda)) (growthDomain lambdaStar) →
      StrictAntiOn (fun lambda => generationGrowth (Klambda lambda)) (growthDomain lambdaStar) →
      (∃ rPlus : ℝ,
        Tendsto (fun lambda => generationGrowth (Klambda lambda)) atTop (𝓝 rPlus) ∧ rPlus < 1) →
      (∃ lambda ∈ growthDomain lambdaStar, 1 < generationGrowth (Klambda lambda)) →
      (∀ lambda ∈ growthDomain lambdaStar, ∀ psi : Lp ℝ 1 μ,
        IsRenewalSolution μ S A (fun t xi => Real.exp (lambda * t) * psi xi) ↔
          Klambda lambda psi = psi) ∧
      ∃ lambdaD : ℝ, lambdaD ∈ growthDomain lambdaStar ∧ generationGrowth (Klambda lambdaD) = 1 ∧
        (∀ lambda ∈ growthDomain lambdaStar, generationGrowth (Klambda lambda) = 1 →
          lambda = lambdaD) ∧
        (∃ psi : Lp ℝ 1 μ, 0 ≤ psi ∧ psi ≠ 0 ∧ Klambda lambdaD psi = psi ∧
          IsRenewalSolution μ S A (fun t xi => Real.exp (lambdaD * t) * psi xi)) ∧
        (0 < lambdaD ↔ 1 < generationGrowth K) ∧
        (lambdaD < 0 ↔ generationGrowth K < 1))

end WantedExt.Biology.Epidemiology.HeterogeneousNextGenerationOperatorWanted
