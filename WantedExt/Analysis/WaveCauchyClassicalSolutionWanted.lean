/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Manifold.Riemannian.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

open scoped Manifold

namespace MathlibExt.Analysis.WaveCauchyClassicalSolutionWanted

/-- **Classical solution of the free wave Cauchy problem in Euclidean space.** In spatial
dimension $n \ge 2$, prescribe a displacement $f$ and a velocity $g$, both real-valued on
$\mathbb{R}^n$. This is the predicate that $u$ is a classical solution with speed one and data
$(f, g)$: a function $u \in C^2(\mathbb{R} \times \mathbb{R}^n)$ satisfying the wave equation
$\partial_t^2 u(t,x) = \Delta_x u(t,x)$ for every time $t$ and point $x$, with initial data
$u(0,x) = f(x)$ and $\partial_t u(0,x) = g(x)$ for every $x$, where $\Delta_x$ is the
Laplacian in the spatial variable. It asserts no existence of such a $u$. (Driver, *Analysis
Tools with Applications*, §33.4; Hunter, *Notes on Partial Differential Equations*, §7.1.) -/
def_wanted WaveCauchyClassicalSolution (n : ℕ) (hn : 2 ≤ n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    { P : Prop //
      P ↔ (ContDiffOn ℝ 2 u Set.univ ∧
        (∀ t x, deriv (deriv (fun s => u (s, x))) t =
          Manifold.laplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y => u (t, y)) x) ∧
        (∀ x, u (0, x) = f x) ∧
        (∀ x, deriv (fun t => u (t, x)) 0 = g x)) }

end MathlibExt.Analysis.WaveCauchyClassicalSolutionWanted
