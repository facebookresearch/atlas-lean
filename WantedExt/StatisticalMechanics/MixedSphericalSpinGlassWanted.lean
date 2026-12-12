/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

/-!
# Mixed spherical spin-glass Hamiltonians

The mixed spherical spin-glass Hamiltonian with mixture ξ is a smooth centered isotropic
Gaussian random field on the sphere of radius √N in ℝ^N whose covariance is N ξ of the
normalized overlap.
-/

@[expose] public noncomputable section

namespace MathlibExt.StatisticalMechanics.MixedSphericalSpinGlassWanted

open MeasureTheory ProbabilityTheory Filter Topology

/-- The sphere S^{N-1}(√N) = {σ ∈ ℝ^N : ‖σ‖₂² = N} of radius √N. -/
abbrev sphereSqrt (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.sphere 0 (Real.sqrt N)

/-- The normalized overlap R(σ, σ') = ⟨σ, σ'⟩ / N. -/
def normalizedOverlap (N : ℕ) (σ σ' : EuclideanSpace ℝ (Fin N)) : ℝ :=
  inner ℝ σ σ' / N

/-- The mixture ξ(t) = ∑_{p ≥ 2} γ_p² t^p. -/
def mixture (γ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' p : ℕ, if 2 ≤ p then γ p ^ 2 * t ^ p else 0

/-- The indices (p, (i₁, …, i_p)) of the couplings J^{(p)}_{i₁…i_p}, for p ≥ 2 and
1 ≤ i₁, …, i_p ≤ N. -/
abbrev CouplingIndex (N : ℕ) : Type :=
  Σ p : {p : ℕ // 2 ≤ p}, (Fin p.1 → Fin N)

/-- The law of a family of independent standard Gaussian couplings. -/
def couplingLaw (N : ℕ) : Measure (CouplingIndex N → ℝ) :=
  Measure.infinitePi fun _ => gaussianReal 0 1

/-- The pure p-spin component H_{N,p}(σ) = N^{-(p-1)/2} ∑ J^{(p)}_{i₁…i_p} σ_{i₁} ⋯ σ_{i_p}
of a coupling family J, for p ≥ 2, and 0 for p < 2. -/
def pureComponent (N p : ℕ) (J : CouplingIndex N → ℝ) (σ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if hp : 2 ≤ p then
    ((N : ℝ) ^ (((p : ℝ) - 1) / 2))⁻¹ *
      ∑ i : Fin p → Fin N, J ⟨⟨p, hp⟩, i⟩ * ∏ k, σ (i k)
  else 0

/-- A mixture is pure when ξ(t) = t^p for a single integer p ≥ 2. -/
def IsPureMixture (γ : ℕ → ℝ) : Prop :=
  ∃ p : ℕ, 2 ≤ p ∧ ∀ t : ℝ, mixture γ t = t ^ p

/-- A mixture is non-pure when γ_p > 0 for at least two distinct indices p ≥ 2. -/
def IsNonPureMixture (γ : ℕ → ℝ) : Prop :=
  ∃ p q : ℕ, 2 ≤ p ∧ 2 ≤ q ∧ p ≠ q ∧ 0 < γ p ∧ 0 < γ q

/-- **Isotropic Gaussian random fields on the high-dimensional sphere.** Let N ≥ 2 and let
S^{N-1}(√N) = {σ ∈ ℝ^N : ‖σ‖₂² = N}. The normalized overlap of two points of the sphere is
R(σ, σ') = ⟨σ, σ'⟩ / N, which lies in [-1, 1]. Let ξ(t) = ∑_{p ≥ 2} γ_p² t^p with every
γ_p ≥ 0, ξ(1) > 0 and radius of convergence strictly larger than 1; then ξ'(1) and ξ''(1)
are finite and strictly positive.

The mixed spherical spin-glass Hamiltonian with mixture ξ is
H_N(σ) = ∑_{p ≥ 2} γ_p H_{N,p}(σ), where
H_{N,p}(σ) = N^{-(p-1)/2} ∑_{i₁, …, i_p = 1}^N J^{(p)}_{i₁…i_p} σ_{i₁} ⋯ σ_{i_p} and the
couplings J^{(p)}_{i₁…i_p} (p ≥ 2, 1 ≤ i₁, …, i_p ≤ N) are independent standard Gaussian
random variables. It is a smooth centered Gaussian random field on S^{N-1}(√N) with the
rotation-invariant (isotropic) covariance E[H_N(σ) H_N(σ')] = N ξ(R(σ, σ')), and it is the
unique centered Gaussian random field on the sphere, in law, with this covariance. A mixture is
pure when ξ(t) = t^p for a single p ≥ 2 (`IsPureMixture`), and non-pure when at least two
distinct indices p have γ_p > 0 (`IsNonPureMixture`), equivalently when
ξ''(1) ξ(1) + ξ'(1) ξ(1) - ξ'(1)² > 0.

The field is a function of the point σ and of the coupling family J, under `couplingLaw N`.
The bundled subtype records it together with: the range of the overlap; the positivity of
ξ'(1) and ξ''(1); the defining series, as the limit of its partial sums for almost every
coupling family; smoothness, as agreement on the sphere with a C^∞ function on an open
neighbourhood of the sphere for almost every coupling family; the Gaussian process property;
centering; the covariance; uniqueness of the finite-dimensional laws among centered Gaussian
processes with that covariance; and the criterion for a non-pure mixture.

Source: A. Auffinger and G. Ben Arous, "Complexity of random smooth functions on the
high-dimensional sphere", *The Annals of Probability* 41 (2013), 4214–4247, §1,
[doi:10.1214/13-AOP862](https://doi.org/10.1214/13-AOP862); A. Auffinger, G. Ben Arous, and
J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied
Mathematics* 66 (2013), 165–201, §1, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422)
(as cited on the page). -/
public def_wanted mixedSphericalHamiltonian (N : ℕ) (hN : 2 ≤ N) (γ : ℕ → ℝ)
    (hγ : ∀ p, 0 ≤ γ p) (hξ : 0 < mixture γ 1)
    (hrad : ∃ r : ℝ, 1 < r ∧ Summable fun p : ℕ => γ p ^ 2 * r ^ p) :
    { H : sphereSqrt N → (CouplingIndex N → ℝ) → ℝ //
      (∀ σ σ' : sphereSqrt N, normalizedOverlap N σ σ' ∈ Set.Icc (-1 : ℝ) 1) ∧
      (0 < deriv (mixture γ) 1 ∧ 0 < deriv (deriv (mixture γ)) 1) ∧
      (∀ᵐ J ∂couplingLaw N, ∀ σ : sphereSqrt N,
        Tendsto (fun n : ℕ => ∑ p ∈ Finset.range n, γ p * pureComponent N p J σ)
          atTop (𝓝 (H σ J))) ∧
      (∀ᵐ J ∂couplingLaw N, ∃ U : Set (EuclideanSpace ℝ (Fin N)),
        ∃ F : EuclideanSpace ℝ (Fin N) → ℝ,
          IsOpen U ∧ sphereSqrt N ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U ∧
          ∀ σ : sphereSqrt N, F σ = H σ J) ∧
      IsGaussianProcess H (couplingLaw N) ∧
      (∀ σ : sphereSqrt N, ∫ J, H σ J ∂couplingLaw N = 0) ∧
      (∀ σ σ' : sphereSqrt N,
        ∫ J, H σ J * H σ' J ∂couplingLaw N = N * mixture γ (normalizedOverlap N σ σ')) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (G : sphereSqrt N → Ω → ℝ),
        IsGaussianProcess G P →
        (∀ σ : sphereSqrt N, ∫ ω, G σ ω ∂P = 0) →
        (∀ σ σ' : sphereSqrt N,
          ∫ ω, G σ ω * G σ' ω ∂P = N * mixture γ (normalizedOverlap N σ σ')) →
        ∀ I : Finset (sphereSqrt N),
          P.map (fun ω => I.restrict fun σ => G σ ω) =
            (couplingLaw N).map (fun J => I.restrict fun σ => H σ J)) ∧
      (IsNonPureMixture γ ↔
        0 < deriv (deriv (mixture γ)) 1 * mixture γ 1 + deriv (mixture γ) 1 * mixture γ 1 -
          deriv (mixture γ) 1 ^ 2) }

end MathlibExt.StatisticalMechanics.MixedSphericalSpinGlassWanted
