/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Multistability of positive feedback loops of monotone input/output systems

A positivity cone `K ⊆ ℝ^n` is a closed convex pointed cone with nonempty interior; it orders `ℝ^n`
by `x₁ ⪰ x₂ ↔ x₁ - x₂ ∈ K`, with `x₁ ≻ x₂` meaning `x₁ ⪰ x₂` and `x₁ ≠ x₂`, and
`x₁ ≫ x₂ ↔ x₁ - x₂ ∈ int K`. A single-input single-output system `ẋ = f(x, u)`, `y = h(x)` has a
state space `X ⊆ ℝ^n` that is the closure of an open set, an input set `U ⊆ ℝ` and an output map
`h : X → ℝ`, with the standard order on inputs and outputs. Inputs are locally essentially bounded
measurable functions `u : [0, ∞) → U`; `f` and `h` are continuously differentiable (`C¹`; the
convergence argument linearizes the closed loop `ẋ = f(x, h(x))` and applies Hirsch's generic
convergence theorem to it), and the solution `φ(t, ξ, u)` from `ξ ∈ X` exists for all `t ≥ 0` and
stays in `X` (forward completeness and invariance). The system is monotone if `ξ₁ ⪰ ξ₂` and
`u₁ ≥ u₂` almost everywhere imply `φ(t, ξ₁, u₁) ⪰ φ(t, ξ₂, u₂)` for all `t ≥ 0`, and `h` is
monotone. It has a non-degenerate input-to-state characteristic `k_X : U → X` if for each constant
input `u`, `k_X(u)` is the unique globally asymptotically stable equilibrium of `ẋ = f(x, u)` on `X`
and `det D_x f(k_X(u), u) ≠ 0`; its input/output characteristic is `k_Y = h ∘ k_X`. A map
`k : U → U` has non-degenerate fixed points if at every fixed point `k'(u)` exists and `k'(u) ≠ 1`.

**Theorem 3** (Angeli–Sontag 2004). Consider a monotone
single-input single-output system with a non-degenerate I/S and I/O static characteristic, and close
the loop with the unitary positive feedback `u = y`. Then the equilibria of the closed loop
`ẋ = f(x, h(x))` are in one-to-one correspondence with the fixed points of `k_Y`. Moreover, if `k_Y`
has non-degenerate fixed points, the closed-loop system is strongly monotone, and all its
trajectories are bounded, then for almost all initial conditions the solutions converge to the set
of equilibria corresponding to inputs `u` with `k_Y'(u) < 1`.

Encoding. Solutions are taken in integral (Carathéodory) form, and the open-loop and closed-loop
solution maps are given as data with their defining properties (existence, invariance of `X`
and uniqueness), as the source assumes. Global asymptotic stability within `X` is Lyapunov
stability together with attraction of every solution from `X`. The correspondence of equilibria
is `u ↦ k_X(u)`; the closed loop requires `h(X) ⊆ U`. The characteristic `k_X` is a function on
`ℝ` constrained only on `U`, so, as for the source's `k_Y : U → U`, the derivative `k_Y'(u)` is
taken within `U` (`derivWithin`), and the second part assumes that `U` has no isolated points
(`Preperfect U`), so that `k_Y'(u)` is determined by the values of `k_Y` on `U`; a two-sided
derivative would depend on the unconstrained values of `k_X` off `U`. "Almost all initial
conditions" is Lebesgue-almost every point of `X`. Convergence to the set of stable equilibria
is stated as convergence of the trajectory to one of them, `k_X(u)` for a fixed point `u` with
`k_Y'(u) < 1`; this is what the source's argument through the generic convergence theorem for
strongly monotone systems yields, and unlike a distance to the set it does not hold trivially
when the set is empty. Strong monotonicity of the closed loop is a hypothesis of the second part,
as in the source. This is the theorem used by Angeli, Ferrell and Sontag (PNAS 2004) for bistable
positive feedback loops.

Sources: D. Angeli, E. D. Sontag, "Multi-stability in monotone input/output systems", Systems
Control Lett. 51 (2004) 185–202, Sections 2–3, Definitions of monotone systems and static
characteristics, Theorem 3 (arXiv:q-bio/0309002); D. Angeli, J. E. Ferrell Jr., E. D. Sontag,
"Detection of multistability, bifurcations, and hysteresis in a large class of biological
positive-feedback systems", Proc. Natl. Acad. Sci. USA 101 (2004) 1822–1827.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Perfect
public import MathlibExt.Dynamics.MonotoneFeedbackEquilibria

@[expose] public section

namespace WantedExt.Biology.Biophysics.MonotoneFeedbackMultistabilityWanted

open MeasureTheory Filter Topology
open MathlibExt.Dynamics.MonotoneFeedbackEquilibria

variable {n : ℕ}

namespace IOSystem

variable (sys : IOSystem n)

end IOSystem

/-- A map `k` has non-degenerate fixed points on `U`: at every `u ∈ U` with `k u = u`, `k` is
differentiable within `U` and its derivative `k'(u)` within `U` is not `1`. -/
def HasNondegenerateFixedPoints (U : Set ℝ) (k : ℝ → ℝ) : Prop :=
  ∀ u ∈ U, k u = u → DifferentiableWithinAt ℝ k U u ∧ derivWithin k U u ≠ 1

/-- **Generic convergence of the positive feedback loop** (after Angeli–Sontag 2004, Theorem 3,
second part; convergence to a single equilibrium is stronger than the source's convergence to the
set of equilibria, while the $C^1$ regularity of $f$ and $h$ (the source assumes $f$
differentiable), $h(X)\subseteq U$ and that $U$ has no isolated points are assumptions the source
does not state). Consider a single-input single-output system with input set
$U \subseteq \mathbb{R}$, positivity cone $K$, state space $X$ equal to the closure of its interior,
$C^1$ vector field $f$
and output map $h$, and a solution map $\varphi$ giving, for every $\xi \in X$ and every input $u$,
the unique solution from $\xi$ on $[0, \infty)$ that stays in $X$; suppose it is monotone, with a
non-degenerate input-to-state characteristic $k^X$ on $U$. Assume $h(X) \subseteq U$ and that $U$
has no isolated points, so that the derivative $(k^Y)'(u)$ of $k^Y = h \circ k^X$ within $U$ is
determined by $k^Y$ on $U$, and let $\psi(t, \xi)$ be the solution map of the closed loop
$\dot x = f(x, h(x))$: for $\xi \in X$, $t \mapsto \psi(t, \xi)$ is a solution on $[0, \infty)$
that stays in $X$. Suppose $k^Y$ has non-degenerate fixed points on $U$ (derivatives within $U$),
the closed loop is strongly monotone (for $\xi_1, \xi_2 \in X$, $\xi_1 - \xi_2 \in K$ and
$\xi_1 \ne \xi_2$ imply $\psi(t, \xi_1) - \psi(t, \xi_2) \in \operatorname{int} K$ for every
$t > 0$), and every closed-loop trajectory from $X$ is bounded. Then for Lebesgue-almost every
$\xi \in X$ there is a fixed point $u \in U$ of $k^Y$ with $(k^Y)'(u) < 1$ such that
$\psi(t, \xi) \to k^X(u)$ as $t \to \infty$ (the convergence to a single equilibrium is derived
here; the source states convergence to the set of equilibria).

The source's version (Theorem 3, second part): "Moreover, if $k^{\mathcal{Y}}$ has non-degenerate
fixed points, the closed-loop system is strongly monotone, and all trajectories are bounded, then
for almost all initial conditions, solutions converge to the set of equilibria of (5) corresponding
to inputs for which ${k^{\mathcal{Y}}}^{\prime}(u)<1$." (italics not reproduced)

Source: D. Angeli, E. D. Sontag, Systems Control Lett. 51 (2004) 185–202, Theorem 3
(arXiv:q-bio/0309002), read as arXiv:q-bio/0309002v1, Theorem 3 and its proof in Section 7. -/
theorem_wanted ae_tendsto_stableEquilibrium (sys : IOSystem n) (hmono : sys.IsMonotone)
    {kX : ℝ → Fin n → ℝ} (hk : sys.IsNondegenerateCharacteristic kX)
    (hhU : ∀ x ∈ sys.X, sys.h x ∈ sys.U) (hU : Preperfect sys.U)
    (ψ : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (hψ : ∀ ξ ∈ sys.X, IsSolution (fun x _ => sys.f x (sys.h x)) ξ (fun t => ψ t ξ) ∧
      ∀ t, 0 ≤ t → ψ t ξ ∈ sys.X)
    (hfix : HasNondegenerateFixedPoints sys.U (sys.h ∘ kX))
    (hstrong : ∀ ξ₁ ∈ sys.X, ∀ ξ₂ ∈ sys.X, ξ₁ - ξ₂ ∈ sys.K → ξ₁ ≠ ξ₂ →
      ∀ t, 0 < t → ψ t ξ₁ - ψ t ξ₂ ∈ interior sys.K)
    (hbdd : ∀ ξ ∈ sys.X, Bornology.IsBounded (Set.range fun t : Set.Ici (0 : ℝ) => ψ t ξ)) :
    ∀ᵐ ξ ∂(volume.restrict sys.X), ∃ u ∈ sys.U, sys.h (kX u) = u ∧
      derivWithin (sys.h ∘ kX) sys.U u < 1 ∧ Tendsto (fun t => ψ t ξ) atTop (𝓝 (kX u))

end WantedExt.Biology.Biophysics.MonotoneFeedbackMultistabilityWanted
