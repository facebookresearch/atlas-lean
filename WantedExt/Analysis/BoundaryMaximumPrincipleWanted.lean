/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded

open scoped Topology

namespace WantedExt.Analysis.BoundaryMaximumPrincipleWanted

/-- **Boundary maximum principle for subharmonic functions.** Let $\Omega$ be a nonempty,
bounded open subset of $\mathbb C$, and let $u : \mathbb C \to [-\infty,+\infty]$ satisfy
$u(z)<+\infty$ on $\Omega$ and be upper semicontinuous there. Suppose that for every
$\overline{D(c,r)}\subseteq\Omega$ with $r>0$,
$$
u(c)\le\inf_{n\in\mathbb N}\frac{1}{2\pi}\int_0^{2\pi}
\max\{u(c+re^{i\theta}),-n\}\,d\theta.
$$
The infimum defines the extended circular mean, allowing the value $-\infty$.
If $\limsup_{\Omega\ni z\to\xi}u(z)\le0$ for every $\xi\in\partial\Omega$,
then $u(z)\le0$ for every $z\in\Omega$.

Source: J.-P. Demailly,
[*Complex Analytic and Differential Geometry*](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf),
author version of 21 June 2012, Chapter I, §4.C.1, Theorems (4.12) and (4.14), pp. 33–34. -/
public theorem_wanted boundary_maximum_principle
    (Ω : Set ℂ) (u : ℂ → EReal)
    (hΩ_nonempty : Ω.Nonempty) (hΩ_bounded : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω)
    (hu_finite : ∀ z ∈ Ω, u z < ⊤)
    (hu_upper : UpperSemicontinuousOn u Ω)
    (hu_submean : ∀ (c : ℂ) (r : ℝ), 0 < r → Metric.closedBall c r ⊆ Ω →
      u c ≤ ⨅ n : ℕ,
        ((Real.circleAverage (fun z ↦ (max (u z) (-(n : EReal))).toReal) c r : ℝ) : EReal))
    (hu_boundary : ∀ ξ ∈ frontier Ω, Filter.limsup u (𝓝[Ω] ξ) ≤ 0) :
    ∀ z ∈ Ω, u z ≤ 0

end WantedExt.Analysis.BoundaryMaximumPrincipleWanted
