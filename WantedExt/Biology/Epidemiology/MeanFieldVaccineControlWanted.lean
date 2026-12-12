/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Wanted: the primal-dual scheme for spatial SIR with vaccine distribution converges locally

Lee, Liu, Li and Osher pose vaccine distribution on a spatial domain as a mean-field control
problem: the susceptible, infected, recovered and vaccine densities move with momenta that are
the controls, the SIRV continuity equations and the vaccine production and delivery equations are
collected into one nonlinear constraint `A u = 0` for `u = ((ρᵢ, mᵢ)ᵢ, f)`, and the cost
functional is minimised subject to it. Dual variables turn the problem into the saddle-point
problem `min_u max_p g(u) + ⟪A u, p⟫ - f*(p)`, which the source solves with the G-prox form of
the nonlinear primal-dual hybrid gradient scheme, linearising `A` at the current iterate.

This file states the source's convergence result for that scheme (Theorem 3.3). It is local, and
it uses nothing of the epidemic model beyond the properties the source establishes for it: the
cost is strongly convex, the constraint operator is differentiable and continuous with a nonzero
derivative at the saddle point, and the step sizes satisfy `τ⁽ᵏ⁾σ⁽ᵏ⁾ < 1`. It is therefore
stated here for a general nonlinear constraint operator between real Hilbert spaces, the setting
in which the source states and proves it.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.MeanFieldVaccineControlWanted

open Filter Set
open scoped Topology RealInnerProductSpace
open MetaMathlibExt (convexSubdifferential)

/-- **Local convergence of the G-prox nonlinear primal-dual hybrid gradient scheme for the
mean-field control of spatial SIR with vaccine distribution.**

Let `U` and `P` be real Hilbert spaces, let `A : U → P` be differentiable and continuous, let
`g : U → EReal` be the cost and `f* : P → EReal` the Legendre transform appearing in the
saddle-point problem `min_u max_p g(u) + ⟪A u, p⟫ - f*(p)`, with `g` `λ`-strongly convex for some
`λ > 0` and `f*` convex. Let `(u*, p*)` solve the optimality system `0 ∈ H_{u*}(u*, p*)` of the
source's (2.17), that is,

* `-(A_{u*})ᵀ p* ∈ ∂g(u*)`, written here as the continuous linear functional
  `v ↦ -⟪p*, A_{u*} v⟫` being a subgradient of `g` at `u*`, and
* `A u* ∈ ∂f*(p*)`, written here as the functional `q ↦ ⟪A u*, q⟫` being a subgradient of `f*`
  at `p*`,

where `A_u` denotes the derivative of `A` at `u`. Assume `‖A_{u*}‖ > 0`, which with the
continuity of `A` is the source's assumption (3.9), and let the step sizes `τ⁽ᵏ⁾, σ⁽ᵏ⁾` be
positive with `τ⁽ᵏ⁾σ⁽ᵏ⁾ < 1` for every `k`. Then there is `δ > 0` such that every sequence
`(u⁽ᵏ⁾, p⁽ᵏ⁾)` produced by the scheme (3.6),

* `u⁽ᵏ⁺¹⁾` minimises `v ↦ g(v) + ⟪A_{u⁽ᵏ⁾} v, p⁽ᵏ⁾⟫ + ‖v - u⁽ᵏ⁾‖² / (2τ⁽ᵏ⁾)`,
* `p⁽ᵏ⁺¹⁾` maximises
  `q ↦ ⟪A u⁽ᵏ⁾ + A_{u⁽ᵏ⁾}(ũ⁽ᵏ⁺¹⁾ - u⁽ᵏ⁾), q⟫ - f*(q) - ‖(A_{u⁽ᵏ⁾})ᵀ (q - p⁽ᵏ⁾)‖² / (2σ⁽ᵏ⁾)`
  with the extrapolated point `ũ⁽ᵏ⁺¹⁾ = 2u⁽ᵏ⁺¹⁾ - u⁽ᵏ⁾`,

from an initial point with `‖u⁽⁰⁾ - u*‖² + ‖p⁽⁰⁾ - p*‖² < δ²` converges to `(u*, p*)`.

Differentiability of `A` is what lets the scheme linearise it at each iterate, and is implicit in
the source's use of `∇A`; continuity of `A`, the other half of (3.9), already follows from it and
is kept because the source assumes it. The source's dual proximal step is taken in the norm
`‖p‖_{H⁽ᵏ⁾} = ‖(A_{u⁽ᵏ⁾})ᵀ p‖`, which is the last term above and is what makes the step-size
condition independent of the operator norm of `A`.

Source: Wonjun Lee, Siting Liu, Wuchen Li and Stanley Osher, "Mean field control problems for
vaccine distribution", Research in the Mathematical Sciences 9 (2022) 51, Section 3, algorithm
(3.6), assumption (3.9) and Theorem 3.3,
[doi:10.1007/s40687-022-00350-2](https://doi.org/10.1007/s40687-022-00350-2); preprint
[doi:10.48550/arXiv.2104.11887](https://doi.org/10.48550/arXiv.2104.11887). The source states the
result for its own cost (2.8) and constraint operator, and derives it from Theorem 2.11 of
C. Clason and T. Valkonen, "Primal-dual extragradient methods for nonlinear nonsmooth
PDE-constrained optimization", SIAM Journal on Optimization 27 (2017) 1314–1339. -/
public theorem_wanted gProxPDHG_local_convergence
    {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    {A : U → P} {g : U → EReal} {fstar : P → EReal} {lam : ℝ} {ustar : U} {pstar : P}
    {τ σ : ℕ → ℝ} (hAdiff : Differentiable ℝ A) (hAcont : Continuous A) (hlam : 0 < lam)
    (hg : ∀ x y : U, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      g (a • x + b • y) + ((lam / 2 * (a * b) * ‖x - y‖ ^ 2 : ℝ) : EReal) ≤
        (a : EReal) * g x + (b : EReal) * g y)
    (hfstar : ∀ x y : P, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      fstar (a • x + b • y) ≤ (a : EReal) * fstar x + (b : EReal) * fstar y)
    (hgrad : 0 < ‖fderiv ℝ A ustar‖)
    (hprimal : -(innerSL ℝ pstar).comp (fderiv ℝ A ustar) ∈ convexSubdifferential g ustar)
    (hdual : innerSL ℝ (A ustar) ∈ convexSubdifferential fstar pstar)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k) (hstep : ∀ k, τ k * σ k < 1) :
    ∃ δ > 0, ∀ u : ℕ → U, ∀ p : ℕ → P,
      (∀ k, IsMinOn (fun v : U => g v +
          ((⟪fderiv ℝ A (u k) v, p k⟫ + ‖v - u k‖ ^ 2 / (2 * τ k) : ℝ) : EReal))
        univ (u (k + 1))) →
      (∀ k, IsMaxOn (fun q : P =>
          ((⟪A (u k) + fderiv ℝ A (u k) ((2 : ℝ) • u (k + 1) - u k - u k), q⟫ -
            ‖ContinuousLinearMap.adjoint (fderiv ℝ A (u k)) (q - p k)‖ ^ 2 / (2 * σ k) :
              ℝ) : EReal) - fstar q)
        univ (p (k + 1))) →
      ‖u 0 - ustar‖ ^ 2 + ‖p 0 - pstar‖ ^ 2 < δ ^ 2 →
      Tendsto (fun k => (u k, p k)) atTop (𝓝 (ustar, pstar))

end WantedExt.Biology.Epidemiology.MeanFieldVaccineControlWanted
