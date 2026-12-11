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

/-- The domain is open, connected and simply connected, with at least two boundary points in `ℂ`. -/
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

/-- The real exponents `p` for which `|φ'| ^ p` is integrable over `Ω` for every `Ω ⊆ ℂ` in the
class `domainClass` that is open, connected and simply connected with at least two boundary points
in `ℂ`, and every conformal map `φ` of `Ω` onto the unit disk. -/
def UniversalExponents (domainClass : Set ℂ → Prop) : Set ℝ :=
  {p | ∀ (Ω : Set ℂ) (φ : ℂ → ℂ),
    IsAdmissibleDomain Ω →
    domainClass Ω →
    IsConformalMapToUnitDisk Ω φ →
    HasFiniteDerivativeIntegral Ω φ p}

/-- Background for Problem 6.94 of W. K. Hayman and E. F. Lingham, *Research Problems in Function
Theory* (2019): the statement that, over star-like or close-to-convex domains `Ω ⊆ ℂ` that are open,
connected and simply connected with at least two boundary points in `ℂ`, the universal exponent
range is exactly `(4/3, 4)`. D. Bertilsson, *On Brennan's conjecture in conformal mapping*, doctoral
thesis, Royal Institute of Technology (KTH), Stockholm, 1999, §1.1, p. 5, which cites J. E. Brennan,
"The integrability of the derivative in conformal mapping", J. London Math. Soc. (2) 18 (1978),
261–272, https://doi.org/10.1112/jlms/s2-18.2.261, credits the close-to-convex case to Dahlberg and
Lewis (integrability for `4/3 < p < 4`) and notes that for the Koebe function the integral diverges
when `p ≤ 4/3` or `p ≥ 4`. -/
@[nolint defsWithUnderscore] -- Preserve the source helper name during relocation.
def context_starLikeCloseToConvexRange : Prop :=
  UniversalExponents (fun Ω ↦ IsStarLike Ω ∨ IsCloseToConvex Ω) = Ioo (4 / 3 : ℝ) 4

/-- Background for Problem 6.94 of W. K. Hayman and E. F. Lingham, *Research Problems in Function
Theory* (2019): the statement that, for some `τ` with `0 < τ < 1`, every exponent `p` in
`(4/3, 3 + τ)` lies in `UniversalExponents (fun _ ↦ True)`, that is, `|φ'| ^ p` is integrable over
`Ω` for every open, connected and simply connected `Ω ⊆ ℂ` with at least two boundary points in `ℂ`
and every conformal map `φ` of `Ω` onto the unit disk. D. Bertilsson, *On Brennan's conjecture in
conformal mapping*, doctoral thesis, Royal Institute of Technology (KTH), Stockholm, 1999, §1.1,
p. 5, which cites J. E. Brennan, "The integrability of the derivative in conformal mapping", J.
London Math. Soc. (2) 18 (1978), 261–272, https://doi.org/10.1112/jlms/s2-18.2.261, reports that
Brennan, using a harmonic-measure argument of Carleson, increased the upper end of the range
`4/3 < p < 3` to `3 + ε`. -/
@[nolint defsWithUnderscore] -- Preserve the source helper name during relocation.
def context_universalThreePlusTauRange : Prop :=
  ∃ τ : ℝ,
    0 < τ ∧ τ < 1 ∧
      Ioo (4 / 3 : ℝ) (3 + τ) ⊆ UniversalExponents (fun _ ↦ True)

/-- Problem 6.94 (Brennan's conjecture) of W. K. Hayman and E. F. Lingham, *Research Problems in
Function Theory*, Fiftieth Anniversary Edition, Springer, 2019, Chapter 6, pp. 133–184,
https://doi.org/10.1007/978-3-030-25165-9_6: is the set of exponents `p` for which `|φ'| ^ p` is
integrable over `Ω` for every open, connected and simply connected `Ω ⊆ ℂ` with at least two
boundary points in `ℂ` and every conformal map `φ` of `Ω` onto the unit disk exactly `(4/3, 4)`? -/
def statement : Prop :=
  UniversalExponents (fun _ ↦ True) = Ioo (4 / 3 : ℝ) 4

/--
**The universally integrable exponents are exactly $(4/3, 4)$ (claim).** The statement that the
exponents `p` for which `|φ'| ^ p` is integrable over `Ω` for every `Ω ⊆ ℂ` that is open, connected
and simply connected with at least two boundary points in `ℂ` and every conformal map `φ` of `Ω`
onto the unit disk form exactly the interval `(4/3, 4)` (Brennan's conjecture; Problem 6.94 in W. K.
Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary Edition,
Springer, 2019, Chapter 6, pp. 133–184, https://doi.org/10.1007/978-3-030-25165-9_6, cited here for
the statement of the problem only, not for its updates). It is posed in Optimization Constants in
Mathematics, constant 67a (Brennan's conjecture exponent), teorth/optimizationproblems at commit
2c1968cd (26 September 2026),
https://github.com/teorth/optimizationproblems/blob/2c1968cd520b60f1cf3cf50749f7285e800e4e15/constants/67a.md.

D. Bertilsson, *On Brennan's conjecture in conformal mapping*, doctoral thesis, Royal Institute of
Technology (KTH), Stockholm, 1999, §1.1, p. 5, which cites J. E. Brennan, "The integrability of the
derivative in conformal mapping", J. London Math. Soc. (2) 18 (1978), 261–272,
https://doi.org/10.1112/jlms/s2-18.2.261, reports that Brennan formulated this conjecture and,
using a harmonic-measure argument of Carleson, increased the upper end of the range `4/3 < p < 3`
to `3 + ε`. A proof is claimed in OpenAI (2026), unrefereed preprint,
and a shorter proof of a stronger statement in the unrefereed preprint I. Binder, O. Ivrii, I.
Prause and S. Smirnov, "Brennan's Conjecture and the Universal Integral Means Spectrum",
arXiv:2610.23853 (2026), https://arxiv.org/abs/2610.23853.
-/
public theorem_wanted statement_holds : statement

end MathlibExt.Analysis.HaymanProblem694SourceFormulationWanted
