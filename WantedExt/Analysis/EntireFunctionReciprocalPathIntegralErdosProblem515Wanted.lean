/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Paths to infinity with integrable `|f| ^ (-λ)` (Erdős Problem 515)

Erdős Problem 515: for an entire `f` that is not a polynomial, is there a locally rectifiable path
`C` to `∞` with `∫_C |f(z)| ^ (-λ) |dz| < ∞` for every `λ > 0`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section

namespace MathlibExt.Analysis.EntireFunctionReciprocalPathIntegralErdosProblem515Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #515, https://www.erdosproblems.com/515 (status
PROVED). UnsolvedMath record UM-30006912 (`EP-515`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The path is parametrized by arc length (`γ : [0, ∞) → ℂ` with the variation of `γ` on `[s, t]` equal
to `t - s`), so the line integral is `∫₀^∞ |f(γ t)| ^ (-λ) dt`; any locally rectifiable path to `∞`
has such a parametrization. One path serves every `λ`.
-/

/-- Erdős Problem 515: for every entire `f` that is not a polynomial there is a locally rectifiable
path to `∞`, parametrized by arc length `γ : [0, ∞) → ℂ`, with
`∫_γ |f(z)| ^ (-λ) |dz| = ∫₀^∞ |f(γ t)| ^ (-λ) dt < ∞` for every `λ > 0`. -/
def pathWithFiniteReciprocalIntegrals : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) →
    ∃ γ : ℝ → ℂ,
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → eVariationOn γ (Set.Icc s t) = ENNReal.ofReal (t - s)) ∧
      Filter.Tendsto (fun t => ‖γ t‖) Filter.atTop Filter.atTop ∧
      ∀ lam : ℝ, 0 < lam →
        MeasureTheory.IntegrableOn (fun t => ‖f (γ t)‖ ^ (-lam)) (Set.Ici 0)

/--
**Lewis–Rossi–Weitsman theorem on paths with finite reciprocal integrals.**
For every entire function $f$ that is not a polynomial there is one path
$\gamma : [0, \infty) \to \mathbb{C}$, parametrized by arc length (the variation of $\gamma$ on
$[s, t]$ is $t - s$ whenever $0 \le s \le t$) and with $|\gamma(t)| \to \infty$ as $t \to \infty$,
such that $\int_0^\infty |f(\gamma(t))|^{-\lambda} \, dt < \infty$ for every $\lambda > 0$. The same
path serves every $\lambda$.

Source claims: T. F. Bloom, *Erdős Problems*, Problem #515: "Let $f(z)$ be an entire function, not a
polynomial. Does there exist a locally rectifiable path $C$ tending to infinity such that, for every
$\lambda>0$, the integral $\int_C \lvert f(z)\rvert^{-\lambda} \mathrm{d}z$ is finite?" "Huber
[Hu57] proved that for every $\lambda>0$ there is such a path $C_\lambda$ such that this integral is
finite." "This is true. The case when $f$ has finite order was proved by Zhang [Zh77]. The general
case was proved by Lewis, Rossi, and Weitsman [LRW84], who in fact proved this with $\lvert f\rvert$
replaced by $e^u$ where $u$ is any subharmonic function." J. Lewis, J. Rossi and A. Weitsman,
Theorem 1: "Let $u$ be subharmonic in $\mathbb{C}$ and suppose that
$\lim_{r\to\infty} M(r)/\log r = +\infty$. Then there exists a path $\Gamma$ tending to $\infty$
with (1.1) $\int_\Gamma e^{-\lambda u}|dz| < +\infty$ for each $\lambda > 0$"; "The important
feature of Theorem 1 is that $\Gamma$ is independent of $\lambda$."

Source: T. F. Bloom, *Erdős Problems*, Problem #515, <https://www.erdosproblems.com/515>; J. Lewis,
J. Rossi and A. Weitsman, On the growth of subharmonic functions along paths, Ark. Mat. 22 (1984),
109–119, Theorem 1, <https://doi.org/10.1007/BF02384375>. The passage from Theorem 1 to the
arc-length form above is not stated in these sources.
-/
public theorem_wanted pathWithFiniteReciprocalIntegrals_holds : pathWithFiniteReciprocalIntegrals

end MathlibExt.Analysis.EntireFunctionReciprocalPathIntegralErdosProblem515Wanted
