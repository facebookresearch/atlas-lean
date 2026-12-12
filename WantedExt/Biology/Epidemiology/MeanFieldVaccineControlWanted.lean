/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Order.IsLUB

/-!
# Local convergence of the G-prox primal-dual iteration for vaccine distribution

Lee, Liu, Li and Osher (2021) solve their mean-field vaccine distribution problem by writing it
as the saddle-point problem `min_u max_p g(u) + ⟪A(u), p⟫ - f*(p)`, in which `u` collects the
densities, the momenta and the vaccine production rate, `p` collects the dual variables, `g` is
the cost functional and `A(u) = 0` encodes the SIRV constraints, and then running the G-prox
primal-dual hybrid gradient iteration (their (3.6)), which linearises `A` at the current iterate.
Their Theorem 3.3 states that this iteration converges to a saddle point from every start close
enough to it, with step sizes constrained only by `τ σ < 1`.

The statement below is that theorem in a real Hilbert-space setting, with the source's
hypotheses: the standing assumption (3.9) that `A` is continuous and that the derivative at the
saddle point does not vanish, the strong convexity of the cost that the source's §2.3 establishes
for its (2.8), and the step-size condition. The iteration is carried as a hypothesis on the
sequence, as the source's (3.6) defines it, and the saddle point is the one whose neighbourhood
the initial point lies in, so the statement says something about those iterates and not about an
arbitrary convergent sequence.

The saddle point is written as the min-max inequality for the Lagrangian rather than as the
source's first-order condition (2.17); under the convexity assumed here the two agree, and the
inequality needs no subdifferential.

The source proves the theorem from its Lemmas 3.1 and 3.2 together with Theorem 2.11 of Clason,
Mazurenko and Valkonen, whose metric regularity hypothesis its Remark 3.4 discharges. None of
that is formalised here.

Source: Wonjun Lee, Siting Liu, Wuchen Li and Stanley Osher, *Mean field control problems for
vaccine distribution*, [arXiv:2104.11887](https://arxiv.org/abs/2104.11887) (2021), §3 and
Theorem 3.3; published as Research in the Mathematical Sciences 9 (2022) 51.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace WantedExt.Biology.Epidemiology.MeanFieldVaccineControlWanted

open Filter Topology Set

variable {U P : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- **Strong convexity of the cost.** `g` is `lam`-strongly convex: every chord lies above the
function by at least `lam / 2` times the squared distance, weighted by the convex combination.
The source's §2.3 derives this for its cost (2.8) from the quadratic regularisation term. -/
def StronglyConvex (lam : ℝ) (g : U → ℝ) : Prop :=
  ∀ x y : U, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    g (θ • x + (1 - θ) • y) ≤ θ * g x + (1 - θ) * g y - lam / 2 * (θ * (1 - θ)) * ‖x - y‖ ^ 2

/-- **The Lagrangian of the saddle-point problem.** `L(u, p) = g(u) + ⟪A(u), p⟫ - f*(p)`, the
source's (3.3) with its nonlinear constraint operator `A`. -/
noncomputable def lagrangian (g : U → ℝ) (A : U → P) (fstar : P → ℝ) (u : U) (p : P) : ℝ :=
  g u + inner ℝ (A u) p - fstar p

/-- **Saddle point of the Lagrangian.** `(uOpt, pOpt)` minimises the Lagrangian in its primal
argument and maximises it in its dual one: the min-max form of the source's optimality
system (2.17). -/
def IsSaddlePoint (g : U → ℝ) (A : U → P) (fstar : P → ℝ) (uOpt : U) (pOpt : P) : Prop :=
  (∀ p : P, lagrangian g A fstar uOpt p ≤ lagrangian g A fstar uOpt pOpt) ∧
    ∀ u : U, lagrangian g A fstar uOpt pOpt ≤ lagrangian g A fstar u pOpt

/-- **The G-prox primal-dual hybrid gradient iteration.** The source's (3.6): at each step the
primal variable minimises the cost against the adjoint of the linearisation at the current
iterate, plus a proximal term; the primal iterate is extrapolated; and the dual variable
maximises the linearised pairing minus the convex conjugate, with the proximal term measured in
the norm `‖q‖_H = ‖(∇A(u⁽ᵏ⁾))ᵀ q‖`, which is what frees the step sizes from the norm of `A`.
Here `A'` gives the derivative of `A`. -/
structure IsGProxIteration (g : U → ℝ) (A : U → P) (A' : U → (U →L[ℝ] P)) (fstar : P → ℝ)
    (τ σ : ℕ → ℝ) (u : ℕ → U) (p : ℕ → P) : Prop where
  /-- The step sizes are positive. -/
  step_pos : ∀ k, 0 < τ k ∧ 0 < σ k
  /-- The primal step of (3.6). -/
  primal : ∀ k, IsMinOn (fun w : U =>
    g w + inner ℝ w (ContinuousLinearMap.adjoint (A' (u k)) (p k))
      + 1 / (2 * τ k) * ‖w - u k‖ ^ 2) univ (u (k + 1))
  /-- The dual step of (3.6), with the extrapolated primal iterate `2u⁽ᵏ⁺¹⁾ - u⁽ᵏ⁾`. -/
  dual : ∀ k, IsMaxOn (fun q : P =>
    inner ℝ (A (u k) + A' (u k) ((2 : ℝ) • u (k + 1) - u k - u k)) q - fstar q
      - 1 / (2 * σ k) * ‖ContinuousLinearMap.adjoint (A' (u k)) (q - p k)‖ ^ 2) univ (p (k + 1))

/-- **Theorem 3.3 of Lee, Liu, Li and Osher (2021): the G-prox primal-dual iteration converges
locally.** Let the cost `g` be `lam`-strongly convex for some `lam > 0`, let the constraint
operator `A` be continuous with derivative `A'`, and let `(uOpt, pOpt)` be a saddle point of the
Lagrangian at which the derivative does not vanish, the source's standing assumption (3.9). Let
the step sizes satisfy `τ⁽ᵏ⁾ σ⁽ᵏ⁾ < 1` at every step. Then there is a radius `δ > 0` such that
every run of the iteration (3.6) started inside that ball around the saddle point converges to
it.

The source proves this from its Lemmas 3.1 and 3.2 and Theorem 2.11 of Clason, Mazurenko and
Valkonen; the source does not prove Theorem 2.11, and neither is proved here. -/
public theorem_wanted isGProxIteration_tendsto_of_mem_ball
    {g : U → ℝ} {A : U → P} {A' : U → (U →L[ℝ] P)} {fstar : P → ℝ} {lam : ℝ} {uOpt : U} {pOpt : P}
    (_hlam : 0 < lam) (_hg : StronglyConvex lam g)
    (_hA : Continuous A) (_hA' : ∀ w : U, HasFDerivAt A (A' w) w)
    (_hA'ne : A' uOpt ≠ 0)
    (_hsaddle : IsSaddlePoint g A fstar uOpt pOpt) :
    ∃ δ > 0, ∀ (τ σ : ℕ → ℝ) (u : ℕ → U) (p : ℕ → P),
      (∀ k, τ k * σ k < 1) →
      IsGProxIteration g A A' fstar τ σ u p →
      ‖u 0 - uOpt‖ ^ 2 + ‖p 0 - pOpt‖ ^ 2 < δ ^ 2 →
      Tendsto u atTop (𝓝 uOpt) ∧ Tendsto p atTop (𝓝 pOpt)

end WantedExt.Biology.Epidemiology.MeanFieldVaccineControlWanted
