/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Batteries.Util.ProofWanted

@[expose] public section

open Metric Set MeasureTheory

namespace MathlibExt.Analysis.HaymanProblem694SourceFormulationWanted

/-- An open connected subset of the complex plane. -/
def IsPlaneDomain (Ω : Set ℂ) : Prop :=
  IsOpen Ω ∧ IsConnected Ω

/-- The source's admissibility conditions on the domain. -/
def IsAdmissibleDomain (Ω : Set ℂ) : Prop :=
  IsPlaneDomain Ω ∧
    IsSimplyConnected Ω ∧
    ∃ a ∈ frontier Ω, ∃ b ∈ frontier Ω, a ≠ b

/-- A complex-analytic conformal bijection from `Ω` onto the open unit disk. -/
def IsConformalMapToUnitDisk (Ω : Set ℂ) (φ : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ φ Ω ∧
    (∀ z ∈ Ω, deriv φ z ≠ 0) ∧
    BijOn φ Ω (ball 0 1)

/-- Finiteness of the planar-area integral of `|φ'| ^ p` over `Ω`. -/
def HasFiniteDerivativeIntegral (Ω : Set ℂ) (φ : ℂ → ℂ) (p : ℝ) : Prop :=
  IntegrableOn (fun z : ℂ ↦ ‖deriv φ z‖ ^ p) Ω volume

/-- A (closed) Euclidean half-line with initial point `a` and nonzero direction `v`. -/
def halfLine (a v : ℂ) : Set ℂ :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ z = a + t • v}

/-- A domain is star-like when it is star-convex about one of its points. -/
def IsStarLike (Ω : Set ℂ) : Prop :=
  ∃ a ∈ Ω, StarConvex ℝ a Ω

/-- A domain is close-to-convex when its complement is a union of pairwise disjoint half-lines. -/
def IsCloseToConvex (Ω : Set ℂ) : Prop :=
  ∃ R : Set (Set ℂ),
    (∀ r ∈ R, ∃ a v : ℂ, v ≠ 0 ∧ r = halfLine a v) ∧
    (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint r s) ∧
    ⋃₀ R = Ωᶜ

/-- The real exponents for which the asserted integral is finite uniformly over an indicated
class of admissible domains and all conformal maps in the source. -/
def UniversalExponents (domainClass : Set ℂ → Prop) : Set ℝ :=
  {p | ∀ (Ω : Set ℂ) (φ : ℂ → ℂ),
    IsAdmissibleDomain Ω →
    domainClass Ω →
    IsConformalMapToUnitDisk Ω φ →
    HasFiniteDerivativeIntegral Ω φ p}

/-- Background for Problem 6.94: over admissible star-like or close-to-convex domains, the universal
exponent range is exactly `(4/3, 4)`. Brennan proved this: J. E. Brennan, "The integrability of the
derivative in conformal mapping", J. London Math. Soc. (2) 18 (1978), 261–272,
https://doi.org/10.1112/jlms/s2-18.2.261, Theorem 2. -/
@[nolint defsWithUnderscore] -- Preserve the source helper name during relocation.
def context_starLikeCloseToConvexRange : Prop :=
  UniversalExponents (fun Ω ↦ IsStarLike Ω ∨ IsCloseToConvex Ω) = Ioo (4 / 3 : ℝ) 4

/-- Background for Problem 6.94: for some `τ` with `0 < τ < 1`, every exponent in `(4/3, 3 + τ)` is
universal. Brennan proved this: J. E. Brennan, "The integrability of the derivative in conformal
mapping", J. London Math. Soc. (2) 18 (1978), 261–272, https://doi.org/10.1112/jlms/s2-18.2.261. -/
@[nolint defsWithUnderscore] -- Preserve the source helper name during relocation.
def context_universalThreePlusTauRange : Prop :=
  ∃ τ : ℝ,
    0 < τ ∧ τ < 1 ∧
      Ioo (4 / 3 : ℝ) (3 + τ) ⊆ UniversalExponents (fun _ ↦ True)

/-- Problem 6.94 (Brennan's conjecture): is the sharp universal exponent range
exactly `(4/3, 4)`? -/
def statement : Prop :=
  UniversalExponents (fun _ ↦ True) = Ioo (4 / 3 : ℝ) 4

/--
The exponents `p` for which `|φ'| ^ p` is integrable over `Ω` for every admissible domain `Ω` and
every conformal map `φ` of `Ω` onto the unit disk form exactly the interval `(4/3, 4)` (Brennan's
conjecture, Problem 6.94).

Brennan conjectured this in J. E. Brennan, "The integrability of the derivative in conformal
mapping", J. London Math. Soc. (2) 18 (1978), 261–272, https://doi.org/10.1112/jlms/s2-18.2.261,
where he proved that every exponent in `(4/3, 3 + τ)` is universal for some `τ > 0`. A proof is
claimed in the unrefereed preprint OpenAI, "Brennan's conjecture and sharp inverse-square integral
means" (2026),
https://github.com/openai/math/blob/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf,
and a shorter proof of a stronger statement in the unrefereed preprint I. Binder, O. Ivrii, I.
Prause and S. Smirnov, "Brennan's Conjecture and the Universal Integral Means Spectrum",
arXiv:2610.23853 (2026), https://arxiv.org/abs/2610.23853.
-/
public theorem_wanted statement_holds : statement

end MathlibExt.Analysis.HaymanProblem694SourceFormulationWanted
