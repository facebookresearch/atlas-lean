/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Local convergence of the G-prox primal-dual hybrid gradient method for mean-field control

Lee, Liu, Li and Osher formulate the distribution of vaccines in a spatial SIR epidemic as a
mean-field control problem. Susceptible, infected, recovered and vaccine densities move with
momenta as controls, the vaccine has its own production rate `f`, and the constraints
(the SIRV dynamics, with the vaccine equation) are written as `A(u) = 0` for a nonlinear
operator `A` acting on the state-and-control variable `u = ((ρᵢ, mᵢ)ᵢ, f)`. The cost `g` is
the sum of the kinetic (Benamou–Brenier) costs, the penalties, the terminal costs and a
`λ`-strongly convex quadratic regularization, so `g` is `λ`-strongly convex. The saddle-point
problem `min_u max_p g(u) + ⟨A(u), p⟩` is solved by the nonlinear primal-dual hybrid gradient
method with the general-proximal (G-prox) choice of norm on the dual variable, and the source
proves that this method converges locally.

This module states that local convergence theorem (the source's Theorem 3.3). It is stated for
the constraint problem `min g(u)` subject to `A(u) = 0` on abstract real Hilbert spaces `U` and
`P` (in the source `U` and `P` are `L²` spaces of space-time functions and `g` is the cost of
the SIRV problem), and it takes exactly the hypotheses the source lists: a saddle point
`(u*, p*)` solving the optimality system
`[∇A(u*)]ᵀ p* ∈ ∂g(u*)`, `A(u*) = 0`, the condition `‖∇A(u*)‖ > 0` together with the continuity
of `A` (the source's (3.9)), strong convexity of the cost `g`, and step sizes with
`τ⁽ᵏ⁾ σ⁽ᵏ⁾ < 1`.

Sources: W. Lee, S. Liu, W. Li and S. Osher, "Mean field control problems for vaccine
distribution", arXiv:2104.11887 (2021), Section 2 (the SIRV continuity equations, the vaccine
equation, the nonlinear operator `A` and the cost functional) and Section 3 (the saddle-point
formulation, the G-prox method (3.6), assumption (3.9) and Theorem 3.3); published as Research in
the Mathematical Sciences 9 (2022), 51, https://doi.org/10.1007/s40687-022-00350-2. The theorem
is the source's adaptation, with the G-prox norm, of Theorem 2.11 of C. Clason and T. Valkonen,
"Primal-dual extragradient methods for nonlinear nonsmooth PDE-constrained optimization", SIAM
Journal on Optimization 27 (2017), 1314–1339.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Defs

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SpatialSIRVaccineMeanFieldControlWanted

open Filter Topology

variable {U P : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- A function `g : U → [-∞, ∞]` on a real normed space is `lam`-strongly convex: for all `u`,
`v` and `t ∈ [0, 1]`,
`g (t u + (1 - t) v) + (lam / 2) t (1 - t) ‖u - v‖² ≤ t g(u) + (1 - t) g(v)`,
with the arithmetic of `EReal` (in which `0 * ⊤ = 0`). This is the standard definition;
`lam > 0` is not part of it. -/
def IsStronglyConvex (lam : ℝ) (g : U → EReal) : Prop :=
  ∀ u v : U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    g (t • u + (1 - t) • v) + ((lam / 2 * t * (1 - t) * ‖u - v‖ ^ 2 : ℝ) : EReal) ≤
      (t : EReal) * g u + ((1 - t : ℝ) : EReal) * g v

/-- `w` is a subgradient of `g : U → [-∞, ∞]` at `u`, that is `w ∈ ∂g(u)`: for every `v`,
`g u + ⟪w, v - u⟫ ≤ g v` in `EReal`. -/
def IsSubgradient (g : U → EReal) (u w : U) : Prop :=
  ∀ v : U, g u + ((inner ℝ w (v - u) : ℝ) : EReal) ≤ g v

/-- The sequences `u : ℕ → U` and `p : ℕ → P` are iterates of the G-prox primal-dual hybrid
gradient method with the linearization of the operator `A` at the current primal iterate and step
sizes `τ k`, `σ k`, for the constraint problem `min g(u)` subject to `A(u) = 0` (the source's
(3.6) with `f*  = 0`): writing `Aₖ = ∇A(uₖ)` for the Fréchet derivative `fderiv ℝ A (u k)`,

* `u (k + 1)` minimizes `v ↦ g(v) + ⟪v, Aₖᵀ pₖ⟫ + ‖v - uₖ‖² / (2 τₖ)`;
* with `ũ = 2 u (k + 1) - uₖ`, `p (k + 1)` maximizes
  `q ↦ ⟪A(uₖ) + Aₖ (ũ - uₖ), q⟫ - ‖Aₖᵀ (q - pₖ)‖² / (2 σₖ)`.

Here `Aₖᵀ` is the Hilbert-space adjoint, so the last term is the squared norm of `q - pₖ` in the
G-prox norm `‖q‖²_{H} = ‖Aₖᵀ q‖²`. -/
def IsGProxPDHGIteration (g : U → EReal) (A : U → P) (τ σ : ℕ → ℝ) (u : ℕ → U)
    (p : ℕ → P) : Prop :=
  (∀ k : ℕ, ∀ v : U,
      g (u (k + 1)) +
          ((inner ℝ (u (k + 1)) (ContinuousLinearMap.adjoint (fderiv ℝ A (u k)) (p k)) +
            ‖u (k + 1) - u k‖ ^ 2 / (2 * τ k) : ℝ) : EReal) ≤
        g v +
          ((inner ℝ v (ContinuousLinearMap.adjoint (fderiv ℝ A (u k)) (p k)) +
            ‖v - u k‖ ^ 2 / (2 * τ k) : ℝ) : EReal)) ∧
  (∀ k : ℕ, ∀ q : P,
      inner ℝ (A (u k) + fderiv ℝ A (u k) (((2 : ℝ) • u (k + 1) - u k) - u k)) q -
          ‖ContinuousLinearMap.adjoint (fderiv ℝ A (u k)) (q - p k)‖ ^ 2 / (2 * σ k) ≤
        inner ℝ (A (u k) + fderiv ℝ A (u k) (((2 : ℝ) • u (k + 1) - u k) - u k)) (p (k + 1)) -
          ‖ContinuousLinearMap.adjoint (fderiv ℝ A (u k)) (p (k + 1) - p k)‖ ^ 2 / (2 * σ k))

/-- **Local convergence of the G-prox primal-dual hybrid gradient method** (Lee, Liu, Li and Osher,
Theorem 3.3), for the constraint problem `min g(u)` subject to `A(u) = 0` on real Hilbert spaces
`U` and `P`.

Let `(uStar, pStar)` be a saddle point, that is a solution of the optimality system
`[∇A(uStar)]ᵀ pStar ∈ ∂g(uStar)` and `A(uStar) = 0` (the source's (2.17)), where `∇A(u)` is the
Fréchet derivative `fderiv ℝ A u` and `ᵀ` the Hilbert-space adjoint. Assume the source's
(3.9), `‖∇A(uStar)‖ > 0` and the continuity of `u ↦ A(u)`, which is stated here as `A` being
continuously Fréchet differentiable (`ContDiff ℝ 1 A`), as the source's use of (3.9) needs the
bounds on `‖∇A(u)‖` near `uStar` that follow from the continuity of `u ↦ ∇A(u)`. Let the cost
`g : U → [-∞, ∞]` be `lam`-strongly convex for some `lam > 0`, lower semicontinuous, nowhere
`-∞` and finite at `uStar` (the cost of the source is a nonnegative convex lower semicontinuous
functional, finite at the minimizer). Let the step sizes be positive with `τ k * σ k < 1` for
all `k`. Then there is `δ > 0` such that for every sequence of iterates `(u k, p k)` of the G-prox
method (`IsGProxPDHGIteration`) whose starting point satisfies
`‖u 0 - uStar‖² + ‖p 0 - pStar‖² < δ²`, the iterates converge to `(uStar, pStar)` in
`U × H`: `u k → uStar` in `U`, and `p k → pStar` in the norm of the dual space
`H` of the source, `‖p‖²_{H} = ‖[∇A(uStar)]ᵀ p‖²`, that is
`[∇A(uStar)]ᵀ (p k - pStar) → 0` in `U`.

The convergence of the dual variable is stated in the norm of `H`, in which the source's
saddle point lives (`(u*, p*) ∈ L² × H`); this norm is a seminorm on `P` in general, and the
iterates need not converge in the norm of `P` (their component in the kernel of
`[∇A(uStar)]ᵀ` is not controlled by the method). The closeness of the starting point is
measured in the norm of `U × P`, as in the source. In the source, `U` and `P` are `L²` spaces
of space-time functions; the theorem is stated for abstract Hilbert spaces. It states the
source's result; it is not proved here, and the source obtains it from Theorem 2.11 of
Clason–Valkonen together with its Lemmas 3.1 and 3.2.

Source: Lee, Liu, Li and Osher, arXiv:2104.11887, Theorem 3.3. -/
theorem_wanted gProxPDHG_localConvergence
    (g : U → EReal) (A : U → P) (uStar : U) (pStar : P) (lam : ℝ)
    (hA : ContDiff ℝ 1 A) (hlam : 0 < lam) (hg : IsStronglyConvex lam g)
    (hg_lsc : LowerSemicontinuous g) (hg_bot : ∀ u, g u ≠ ⊥) (hg_top : g uStar ≠ ⊤)
    (hsub : IsSubgradient g uStar (ContinuousLinearMap.adjoint (fderiv ℝ A uStar) pStar))
    (hzero : A uStar = 0) (hnorm : 0 < ‖fderiv ℝ A uStar‖)
    (τ σ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k) (hτσ : ∀ k, τ k * σ k < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u : ℕ → U) (p : ℕ → P), IsGProxPDHGIteration g A τ σ u p →
      ‖u 0 - uStar‖ ^ 2 + ‖p 0 - pStar‖ ^ 2 < δ ^ 2 →
        Tendsto u atTop (𝓝 uStar) ∧
          Tendsto (fun k => ContinuousLinearMap.adjoint (fderiv ℝ A uStar) (p k - pStar))
            atTop (𝓝 0)

end WantedExt.Biology.Epidemiology.SpatialSIRVaccineMeanFieldControlWanted
