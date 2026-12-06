/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Basic

/-!
# Timelike curves and Cauchy hypersurfaces

We define piecewise smooth future-directed timelike curves, inextendible curves, and Cauchy
hypersurfaces of a spacetime, following A. Bernal and M. Sánchez, *On smooth Cauchy hypersurfaces
and Geroch's splitting theorem*, Comm. Math. Phys. 243 (2003), §2 (arXiv:gr-qc/0306108), and
B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983).

## Main definitions

* `Lorentzian.Spacetime.IsFutureTimelikeCurve S γ`: `γ : ℝ → M` is a piecewise smooth
  future-directed timelike curve.
* `Lorentzian.IsInextendibleCurve γ`: `γ` has no endpoint, neither as `t → ∞` nor as
  `t → -∞`.
* `Lorentzian.Spacetime.IsCauchyHypersurface S C`: every inextendible piecewise smooth
  future-directed timelike curve meets `C` at exactly one parameter value.

## Implementation notes

A curve is piecewise smooth (O'Neill's convention) when its domain splits at a locally finite set of
break points into closed intervals on each of which it is `C^∞`; at a break point the two
one-sided velocities may differ. It is timelike and future-directed when
every velocity, the one-sided ones at break points included, is future-directed timelike; in
particular the two velocities at a break point lie in the same (future) time cone.

The curves are parametrized by all of `ℝ`. This loses no generality: an inextendible curve has an
open interval `(a, b)` as domain (a closed end would be an endpoint), and composing with an
increasing smooth diffeomorphism `ℝ ≃ (a, b)` keeps it piecewise smooth, future-directed timelike
and inextendible, and keeps the parameter values at which it meets a set in bijection. A
past-directed timelike curve becomes future-directed when reversed.

A Cauchy hypersurface (Bernal-Sánchez, §2) is a subset met exactly once by every inextendible
timelike curve. In a connected spacetime, as assumed by Bernal-Sánchez, it is then a closed,
achronal, connected topological hypersurface met by every inextendible causal curve, possibly
along a null segment (Bernal-Sánchez, §2, citing O'Neill, Lemma 14.29; not formalized here).
Inextendible causal curves are not required to meet it exactly once. Other sources (Witten,
arXiv:1901.03928, §3.1; J. Senovilla and D. Garfinkle, *The 1965
Penrose singularity theorem*, Class. Quantum Grav. 32 (2015), §4, arXiv:1410.5226) define a
Cauchy hypersurface as an achronal (spacelike) hypersurface met by every inextendible causal
curve; for the noncompact Cauchy hypersurface in Penrose's theorem the choice does not matter,
since a spacetime with a Cauchy hypersurface in the sense used here has a smooth spacelike
Cauchy hypersurface homeomorphic to it (Bernal-Sánchez, abstract and Proposition 2.5), but that
bridge is not formalized here.
-/

@[expose] public section

open Bundle Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace Spacetime

variable (S : Spacetime I M)

/-- **Piecewise smooth future-directed timelike curves.** Let $(M, g)$ be a time-oriented
spacetime. A curve $\gamma : \mathbb{R} \to M$ is a piecewise smooth future-directed timelike
curve when $\gamma$ is continuous and there is a set $B \subseteq \mathbb{R}$ of break points,
with finitely many points in every bounded interval, such that for all $a < b$ with no point of
$B$ in $(a, b)$: $\gamma$ is $C^\infty$ on $[a, b]$, and for every $t \in [a, b]$ the velocity of
$\gamma|_{[a, b]}$ at $t$ (one-sided at $a$ and $b$) is future-directed timelike.
Source: O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (piecewise smooth
timelike curves); Witten, arXiv:1901.03928, §2. -/
def IsFutureTimelikeCurve (γ : ℝ → M) : Prop :=
  Continuous γ ∧ ∃ B : Set ℝ, (∀ a b : ℝ, (B ∩ Icc a b).Finite) ∧
    ∀ a b : ℝ, a < b → Disjoint (Ioo a b) B →
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b) ∧
        ∀ t ∈ Icc a b, S.IsFutureTimelike (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t (1 : ℝ))

end Spacetime

/-- **Inextendible curves.** A curve $\gamma : \mathbb{R} \to M$ is inextendible when it has no
future endpoint and no past endpoint: $\gamma(t)$ converges to no point of $M$ as
$t \to \infty$, nor as $t \to -\infty$.
Source: Witten, arXiv:1901.03928, §3.1; Bernal-Sánchez, arXiv:gr-qc/0306108, §2. -/
def IsInextendibleCurve (γ : ℝ → M) : Prop :=
  (¬ ∃ p : M, Tendsto γ atTop (𝓝 p)) ∧ ¬ ∃ p : M, Tendsto γ atBot (𝓝 p)

namespace Spacetime

variable (S : Spacetime I M)

/-- **Cauchy hypersurfaces.** A subset $C$ of a spacetime $M$ is a Cauchy hypersurface when every
inextendible piecewise smooth future-directed timelike curve $\gamma : \mathbb{R} \to M$ meets
$C$ at exactly one parameter value: there is exactly one $t \in \mathbb{R}$ with
$\gamma(t) \in C$.
Source: Bernal-Sánchez, Comm. Math. Phys. 243 (2003), §2 (arXiv:gr-qc/0306108): "a subset S
that is met exactly once by every inextendible timelike curve". -/
def IsCauchyHypersurface (C : Set M) : Prop :=
  ∀ γ : ℝ → M, S.IsFutureTimelikeCurve γ → IsInextendibleCurve γ → ∃! t : ℝ, γ t ∈ C

end Spacetime

end Lorentzian
