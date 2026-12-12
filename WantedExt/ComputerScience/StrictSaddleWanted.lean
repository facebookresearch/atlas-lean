/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Topology.Order.LocalExtr

namespace StrictSaddle

/-- **Infimum of the Hessian Rayleigh quotient.** For a real-valued function on ℝᵈ and a point x,
take the infimum of the Rayleigh quotient of the derivative of its gradient at x over all
nonzero vectors. -/
public noncomputable def minHessianEigenvalue {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ v : {v : EuclideanSpace ℝ (Fin d) // v ≠ 0},
    (fderiv ℝ (gradient f) x).rayleighQuotient v

/-- **A specification for three strict-saddle predicates.** Fix a real-valued function f on ℝᵈ.
Let m(x) be the infimum of the Hessian Rayleigh quotient over nonzero vectors, with
H(x) = D(∇f)(x). A point x is a strict saddle iff ∇f(x) = 0 and m(x) < 0.
For ε,ρ > 0 and a globally ρ-Lipschitz Hessian in operator norm, x is approximately
second-order stationary iff ‖∇f(x)‖ ≤ ε and m(x) ≥ −√(ρε).
For α,γ,ε,δ > 0, the robust property holds iff every x has ‖∇f(x)‖ ≥ ε or m(x) ≤ −γ,
or there is a local minimiser z with ‖x−z‖ ≤ δ such that f is α-strongly convex on the
closed ball of radius 2δ about z. All vector norms are Euclidean; strong convexity uses
Mathlib's modulus α / 2 * r². This specification imposes no positivity condition on d
and no differentiability condition on f. -/
public structure StrictSaddleDefinitions (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) where
  strictSaddlePoint : EuclideanSpace ℝ (Fin d) → Prop
  secondOrderStationaryPoint : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → Prop
  strictSaddleProperty : ℝ → ℝ → ℝ → ℝ → Prop
  strictSaddlePoint_iff : ∀ x,
    strictSaddlePoint x ↔ gradient f x = 0 ∧ minHessianEigenvalue f x < 0
  secondOrderStationaryPoint_iff : ∀ (ε ρ : ℝ), 0 < ε → 0 < ρ →
    (∀ x y : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ ρ * ‖x - y‖) →
    ∀ x, secondOrderStationaryPoint ε ρ x ↔
      ‖gradient f x‖ ≤ ε ∧ -Real.sqrt (ρ * ε) ≤ minHessianEigenvalue f x
  strictSaddleProperty_iff : ∀ (α γ ε δ : ℝ),
    0 < α → 0 < γ → 0 < ε → 0 < δ →
    (strictSaddleProperty α γ ε δ ↔ ∀ x : EuclideanSpace ℝ (Fin d),
      ε ≤ ‖gradient f x‖ ∨ minHessianEigenvalue f x ≤ -γ ∨
        ∃ xstar : EuclideanSpace ℝ (Fin d), IsLocalMin f xstar ∧
          ‖x - xstar‖ ≤ δ ∧ StrongConvexOn (Metric.closedBall xstar (2 * δ)) α f)

/-- **Construct three strict-saddle predicates.** Given d > 0 and a C² function f : ℝᵈ → ℝ,
supply predicates with the following specification.
Let m(x) be the infimum of the Hessian Rayleigh quotient over nonzero vectors, with
H(x) = D(∇f)(x). A point x is a strict saddle iff ∇f(x) = 0 and m(x) < 0.
For ε,ρ > 0 and a globally ρ-Lipschitz Hessian in operator norm, x is approximately
second-order stationary iff ‖∇f(x)‖ ≤ ε and m(x) ≥ −√(ρε).
For α,γ,ε,δ > 0, the robust property holds iff every x has ‖∇f(x)‖ ≥ ε or m(x) ≤ −γ,
or there is a local minimiser z with ‖x−z‖ ≤ δ such that f is α-strongly convex on the
closed ball of radius 2δ about z. All vector norms are Euclidean; strong convexity uses
Mathlib's modulus α / 2 * r².

Source: R. Ge, F. Huang, C. Jin, and Y. Yuan, *Escaping from saddle points — online stochastic
gradient for tensor decomposition*, COLT 2015, PMLR 40, 797–842, Definition 5,
https://proceedings.mlr.press/v40/Ge15.html

Source: C. Jin, R. Ge, P. Netrapalli, S. M. Kakade, and M. I. Jordan, *How to escape saddle points
efficiently*, ICML 2017, PMLR 70, 1724–1732, Definitions 3, 4 and 6,
https://proceedings.mlr.press/v70/jin17a.html. -/
public def_wanted strictSaddleDefinitions (d : ℕ) (hd : 0 < d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) :
    StrictSaddleDefinitions d f

end StrictSaddle
