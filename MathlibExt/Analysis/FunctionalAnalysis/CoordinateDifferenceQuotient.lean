/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall

/-!
# Coordinate difference quotients on an open set

For an open set $\Omega \subseteq \mathbb{R}^n$, a locally integrable function $u$ on $\Omega$, an
open set $V$ whose closure is compact and contained in $\Omega$, and a real step $h$ with
$0 < |h| < \operatorname{dist}(V, \partial\Omega)$, the coordinate difference quotients of $u$ at a
point $x \in V$ are $D^h_j u(x) = (u(x + h e_j) - u(x))/h$, and $D^h u(x)$ is the vector of them.
This module defines $D^h u$ as a function on $V$.

## Main definitions

* `coordDiffQuotient`: the vector $D^h u(x) = (D^h_1 u(x), \dots, D^h_n u(x))$.

## Implementation notes

The hypotheses on $\Omega$, $u$, $V$ and $h$ are the setting of the definition; its formula does
not use them, so they are arguments named with a leading underscore. The distance from $V$ to the
boundary is taken in $[0, +\infty]$, so it is $+\infty$ when the boundary is empty, as for
$\Omega = \mathbb{R}^n$, where every step $h \ne 0$ is allowed (`stepBound_univ`).

## References

* [J. Kinnunen, *Sobolev Spaces* (§2.5, Definition 2.31 and the remark after it,
  p. 51)][kinnunen2026sobolev]
-/

@[expose] public section

open MeasureTheory
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted

namespace MathlibExt.Analysis.FunctionalAnalysis.CoordinateDifferenceQuotient

/-- **Coordinate difference quotients on an open set.** Let $n$ be a natural number, let
$\Omega \subseteq \mathbb{R}^n$ be open, where $\mathbb{R}^n$ carries the Euclidean norm, and let
$u : \mathbb{R}^n \to \mathbb{R}$ be locally integrable on $\Omega$: $u$ is Lebesgue integrable
on every compact subset of $\Omega$. Let $V$ be an open set whose closure is compact and contained
in $\Omega$, write $\partial\Omega$ for the boundary of $\Omega$, and let
$\operatorname{dist}(V, \partial\Omega) \in [0, +\infty]$ be the infimum of $|y - z|$ over
$y \in V$ and $z \in \partial\Omega$, which is $+\infty$ when $\partial\Omega$ is empty. For a
real step $h$ with $0 < |h| < \operatorname{dist}(V, \partial\Omega)$ and a point $x \in V$, the
coordinate difference quotients of $u$ at $x$ are

$$
D^h_j u(x) = \frac{u(x + h e_j) - u(x)}{h}, \qquad j = 1, \dots, n,
$$

where $e_j$ is the $j$-th coordinate unit vector of $\mathbb{R}^n$, and
$D^h u(x) = (D^h_1 u(x), \dots, D^h_n u(x)) \in \mathbb{R}^n$. Every coordinate uses the same
scalar step $h$. Coordinates are indexed from $0$ to $n - 1$. When $\Omega = \mathbb{R}^n$, the
boundary is empty and every step $h \ne 0$ is allowed. The formula does not use the hypotheses
on $\Omega$, $u$, $V$ and $h$, which are the setting in which the quotients are defined.

Source: introduced here, for the difference quotients of
[J. Kinnunen, *Sobolev Spaces* (§2.5, Definition 2.31 and the remark after it,
p. 51)][kinnunen2026sobolev]. -/
noncomputable def coordDiffQuotient (n : ℕ) (Ω : Set (Rn n)) (_hΩ : IsOpen Ω) (u : Rn n → ℝ)
    (_hu : ∀ K ⊆ Ω, IsCompact K → IntegrableOn u K) (V : Set (Rn n)) (_hV : IsOpen V)
    (_hVc : IsCompact (closure V)) (_hVΩ : closure V ⊆ Ω) (h : ℝ) (_hh : 0 < |h|)
    (_hhV : ENNReal.ofReal |h| < ⨅ y ∈ V, Metric.infEDist y (frontier Ω)) (x : V) : Rn n :=
  WithLp.toLp 2 fun j => (u ((x : Rn n) + h • EuclideanSpace.single j (1 : ℝ)) - u x) / h

-- The `j`-th coordinate of `coordDiffQuotient` is the quotient `(u (x + h e_j) - u x) / h`.
theorem coordDiffQuotient_apply (n : ℕ) (Ω : Set (Rn n)) (hΩ : IsOpen Ω) (u : Rn n → ℝ)
    (hu : ∀ K ⊆ Ω, IsCompact K → IntegrableOn u K) (V : Set (Rn n)) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω) (h : ℝ) (hh : 0 < |h|)
    (hhV : ENNReal.ofReal |h| < ⨅ y ∈ V, Metric.infEDist y (frontier Ω)) (x : V) (j : Fin n) :
    coordDiffQuotient n Ω hΩ u hu V hV hVc hVΩ h hh hhV x j =
      (u ((x : Rn n) + h • EuclideanSpace.single j (1 : ℝ)) - u x) / h :=
  rfl

-- On `Ω = ℝⁿ` the boundary is empty, so the step bound holds for every step `h`.
theorem stepBound_univ (n : ℕ) (V : Set (Rn n)) (h : ℝ) :
    ENNReal.ofReal |h| < ⨅ y ∈ V, Metric.infEDist y (frontier (Set.univ : Set (Rn n))) := by
  simp [frontier_univ, Metric.infEDist_empty]

end MathlibExt.Analysis.FunctionalAnalysis.CoordinateDifferenceQuotient
