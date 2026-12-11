/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.InfiniteVarianceBranchingTails
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# The branching Brownian hitting equation

The deferred step identifies the stationary equation for the probability of a hit in the
independently marked tree. Its consequences for the critical and subcritical tails are
analytic theorems in the domain library.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability Set
open scoped NNReal

namespace PopulationDynamics.InfiniteVarianceBranching

/-- Let $W$ be a probability law on continuous paths whose coordinate process is standard
one-dimensional Brownian motion, and let $\nu$ be an offspring probability law. Suppose
$1<\gamma\le2$, $C>0$, $\mu\le1$, and $f(z)=1-\mu(1-z)+C(1-z)^\gamma$ on $[0,1]$.
In the tree with independent unit-rate exponential lifetimes, offspring of law $\nu$, and
Brownian paths of law $W$, let $p(x)$ be the probability that some particle hits zero when
started from $x$. With $a=1-\mu$, this positive profile has $p(0)=1$, $p(\infty)=0$,
$p''/2=ap+Cp^\gamma$ on $(0,\infty)$ and the decreasing first integral on $[0,\infty)$:
$p'=-2\sqrt{C/(\gamma+1)}p^{1+(\gamma-1)/2}$ if $a=0$, and otherwise
$p'=-\sqrt{2a}\,p\sqrt{1+2Cp^{\gamma-1}/((\gamma+1)a)}$. The case $\gamma=2$ is binary.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §3, equation (5) and the quadrature
leading to Propositions 7 and 8. -/
theorem_wanted originHit_spatialEquation (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (W : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure W]
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W) {μ C₀ γ : ℝ}
    (hγ : γ ∈ Ioc 1 2) (hC : 0 < C₀) (hμ : μ ≤ 1)
    (hν : EqOn (pgf id ν) (fun z => 1 - μ * (1 - z) + C₀ * (1 - z) ^ γ) (Icc 0 1)) :
    SpatialEquation (originHit ν W) (1 - μ) C₀ γ

end PopulationDynamics.InfiniteVarianceBranching
