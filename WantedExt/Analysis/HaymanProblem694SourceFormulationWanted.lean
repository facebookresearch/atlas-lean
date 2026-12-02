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

/-- Known background for Problem 6.94: the sharp universal exponent range over
star-like and close-to-convex domains. -/
@[nolint defsWithUnderscore] -- Preserve the source helper name during relocation.
def context_starLikeCloseToConvexRange : Prop :=
  UniversalExponents (fun Ω ↦ IsStarLike Ω ∨ IsCloseToConvex Ω) = Ioo (4 / 3 : ℝ) 4

/-- Known background for Problem 6.94: a universal interval `(4/3, 3 + τ)` for
some `τ` with `0 < τ < 1`. -/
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
Claimed to hold (unrefereed): Statement: the set of universally integrable exponents equals Ioo(4/3,4) exactly.
Brennan (OpenAI Lean) gives (4/3,4) included; the Koebe domain gives divergence for every p<=4/3
and p>=4 (Lean endpoints plus the classical local computation at z=1 and z=-1), so equality
is claimed to hold. Replayed Brennan theorem gives (4/3,4) included in the universal exponents; the Koebe
domain (BrennanSharp endpoints, replayed, plus the classical local computation for p<4/3 and
p>4) gives failure outside, so the set is exactly Ioo (4/3) 4. Experts confirm Brennan. This
records only the registered targets as reported, unrefereed. Retained companion definitions are
not promoted to proved or wanted assertions; no external proof was replayed or imported by this
migration. Source: OpenAI, "Brennan's conjecture and sharp inverse-square integral means" (Sep
24 2026),
https://github.com/openai/math/blob/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/Brennan.json (solution module
OAI.Analysis.IntegralMeans.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Binder, Ivrii, Prause, Smirnov, "Brennan's Conjecture and the Universal Integral Means
Spectrum", arXiv:2610.23853 (Oct 16 2026), https://arxiv.org/abs/2610.23853. Moved from
`OpenConjectures/Analysis/HaymanProblem694SourceFormulation`.
-/
public theorem_wanted statement_holds : statement

end MathlibExt.Analysis.HaymanProblem694SourceFormulationWanted
