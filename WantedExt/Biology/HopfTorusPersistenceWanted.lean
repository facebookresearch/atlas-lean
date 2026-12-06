/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Persistence of the invariant torus near the uncoupling limit -/

@[expose] public section

namespace WantedExt.Biology.HopfTorusPersistenceWanted

open Filter Topology Metric
open scoped Matrix.Norms.Elementwise

/-- The phase space of two complex oscillators. -/
abbrev PhaseSpace := ℂ × ℂ

/-- All linear and cubic coupling monomials in the oscillators and their conjugates. -/
noncomputable def coupling (a : Fin 4 → ℂ) (b : Fin 4 → Fin 4 → Fin 4 → ℂ)
    (z w : ℂ) : ℂ :=
  let u : Fin 4 → ℂ := ![z, w, star z, star w]
  (∑ i, a i * u i) + ∑ i, ∑ j, ∑ k, b i j k * u i * u j * u k

/-- The vector field
$(z_1, z_2) \mapsto (z_1(\lambda + i\omega + \alpha |z_1|^2) + \varepsilon G(z_1, z_2),
z_2(\lambda + i\omega + \alpha |z_2|^2) + \varepsilon G(z_2, z_1))$ of two identical Hopf
oscillators, $G$ the coupling. -/
noncomputable def field (lam ω : ℝ) (α : ℂ) (a : Fin 4 → ℂ)
    (b : Fin 4 → Fin 4 → Fin 4 → ℂ) (ε : ℝ) (z : PhaseSpace) : PhaseSpace :=
  (z.1 * ((lam : ℂ) + (ω : ℂ) * Complex.I + α * (‖z.1‖ ^ 2 : ℝ)) +
      (ε : ℂ) * coupling a b z.1 z.2,
    z.2 * ((lam : ℂ) + (ω : ℂ) * Complex.I + α * (‖z.2‖ ^ 2 : ℝ)) +
      (ε : ℂ) * coupling a b z.2 z.1)

/-- The radius $\sqrt{-\lambda / \operatorname{Re} \alpha}$ of the uncoupled limit cycle (for
$\lambda > 0 > \operatorname{Re} \alpha$; the expression is $0$ when
$-\lambda / \operatorname{Re} \alpha \le 0$). -/
noncomputable def radius (lam : ℝ) (α : ℂ) : ℝ := Real.sqrt (-lam / α.re)

/-- The standard product of two unit circles. -/
def unitTorus : Set PhaseSpace := {z | ‖z.1‖ = 1 ∧ ‖z.2‖ = 1}

/-- Scaling the standard torus to the uncoupled torus. -/
noncomputable def baseEmbedding (lam : ℝ) (α : ℂ) (z : PhaseSpace) : PhaseSpace :=
  radius lam α • z

/-- The two coordinate limit cycles, with the nonzero oscillator at its limit-cycle radius. -/
def baseSaddle (lam : ℝ) (α : ℂ) (j : Fin 2) : Set PhaseSpace :=
  if j = 0 then {z | ‖z.1‖ = radius lam α ∧ z.2 = 0}
  else {z | z.1 = 0 ∧ ‖z.2‖ = radius lam α}

/-- A C¹ embedding of the standard two-torus: a topological embedding with injective
real derivative on its tangent planes. The ambient extension provides its C¹ topology. -/
def IsTorusEmbedding (f : PhaseSpace → PhaseSpace) : Prop :=
  ContDiff ℝ 1 f ∧ IsEmbedding (fun z : unitTorus => f z) ∧
    ∀ z ∈ unitTorus, ∀ v : PhaseSpace,
      (star z.1 * v.1).re = 0 → (star z.2 * v.2).re = 0 →
        fderiv ℝ f z v = 0 → v = 0

/-- $f$ and $g$ are $\eta$-close in $C^1$ on the standard torus:
$\|f z - g z\| + \|Df(z) - Dg(z)\| < \eta$ at every $z$ of the torus, $Df$ the real derivative
on $\mathbb{C} \times \mathbb{C}$. -/
def C1Within (f g : PhaseSpace → PhaseSpace) (η : ℝ) : Prop :=
  ∀ z ∈ unitTorus, ‖f z - g z‖ + ‖fderiv ℝ f z - fderiv ℝ g z‖ < η

/-- Invariance by complete trajectories, forward existence near the set, Lyapunov stability,
and local attraction. Stability and attraction apply to every forward solution. -/
def IsStableInvariant (F : PhaseSpace → PhaseSpace) (S : Set PhaseSpace) : Prop :=
  (∀ x ∈ S, ∃ γ : ℝ → PhaseSpace, γ 0 = x ∧
    IsIntegralCurve γ (fun _ => F) ∧ ∀ t, γ t ∈ S) ∧
  (∃ δ > 0, ∀ x, infDist x S < δ →
    ∃ γ : ℝ → PhaseSpace, γ 0 = x ∧ IsIntegralCurveOn γ (fun _ => F) (Set.Ici 0)) ∧
  (∀ η > 0, ∃ δ > 0, ∀ γ : ℝ → PhaseSpace,
    IsIntegralCurveOn γ (fun _ => F) (Set.Ici 0) → infDist (γ 0) S < δ →
      ∀ t ≥ 0, infDist (γ t) S < η) ∧
  (∃ δ > 0, ∀ γ : ℝ → PhaseSpace,
    IsIntegralCurveOn γ (fun _ => F) (Set.Ici 0) → infDist (γ 0) S < δ →
      Tendsto (fun t => infDist (γ t) S) atTop (𝓝 0))

/-- The real coordinates $(\operatorname{Re} z_1, \operatorname{Im} z_1, \operatorname{Re} z_2,
\operatorname{Im} z_2)$ of a point of $\mathbb{C} \times \mathbb{C}$, in this order. -/
def coordinates (z : PhaseSpace) : Fin 4 → ℝ := ![z.1.re, z.1.im, z.2.re, z.2.im]

/-- The inverse real-coordinate identification. -/
def ofCoordinates (x : Fin 4 → ℝ) : PhaseSpace :=
  ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I, (x 2 : ℂ) + (x 3 : ℂ) * Complex.I)

/-- The real Jacobian in the standard four coordinates. -/
noncomputable def jacobian (F : PhaseSpace → PhaseSpace) (z : PhaseSpace) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => coordinates (fderiv ℝ F z (ofCoordinates (Pi.single j 1))) i

/-- The characteristic polynomial of the complexified monodromy matrix. -/
noncomputable def floquetPolynomial (M : Matrix (Fin 4) (Fin 4) ℝ) : Polynomial ℂ :=
  (M.map (algebraMap ℝ ℂ)).charpoly

/-- A nonconstant periodic solution with a hyperbolic saddle orbit: its monodromy solves the
variational equation, its flow multiplier 1 is simple, all transverse multipliers avoid the
unit circle, and there are both contracting and expanding transverse multipliers. -/
def IsSaddleCycle (F : PhaseSpace → PhaseSpace) (γ : ℝ → PhaseSpace) : Prop :=
  IsIntegralCurve γ (fun _ => F) ∧ (∃ t, γ t ≠ γ 0) ∧
    ∃ T > 0, (∀ t, γ (t + T) = γ t) ∧
      ∃ M : ℝ → Matrix (Fin 4) (Fin 4) ℝ, M 0 = 1 ∧
        (∀ t, HasDerivAt M (jacobian F (γ t) * M t) t) ∧
        (floquetPolynomial (M T)).rootMultiplicity 1 = 1 ∧
        (∀ μ : ℂ, (floquetPolynomial (M T)).IsRoot μ → μ = 1 ∨ ‖μ‖ ≠ 1) ∧
        (∃ μ : ℂ, (floquetPolynomial (M T)).IsRoot μ ∧ ‖μ‖ < 1) ∧
        (∃ μ : ℂ, (floquetPolynomial (M T)).IsRoot μ ∧ 1 < ‖μ‖)

/-- **Persistence near the uncoupling limit.** For fixed λ > 0 and ω, a supercritical cubic
coefficient α (Re α < 0) with nonzero angular speed ω − λ Im α / Re α ≠ 0 of the uncoupled
cycles, and fixed linear and cubic coupling coefficients, the exchange-symmetric Hopf system has
a stable invariant two-torus and two hyperbolic saddle periodic orbits for every ε in an
inclusive interval [0, ε₀], with ε₀ > 0. The torus embeddings converge in C¹ to the uncoupled
radius-scaled product of circles, and the saddle orbits converge in Hausdorff distance to the
two coordinate limit cycles at the limit-cycle radius, as ε tends to zero from above; at ε = 0
they equal them. The threshold may depend on all the fixed parameters. At zero angular speed
the uncoupled circles consist of equilibria.

The source states this for its rotation-equivariant normal form (3), whose coupling terms are
among the linear and cubic monomials allowed here: "For a fixed value of λ>0, there exists
ε₀ = ε₀(λ) such that, for any 0 ≤ ε ≤ ε₀, system (3) has a stable 2-dimensional torus T_ε that
is C¹-close to T₀" (Lemma 1), and, just before it, "for λ > 0 fixed and ε small enough, there
exist periodic orbits S²_ε and S³_ε that are C¹-close to the unperturbed ones."

Source: A. Pérez-Cervera, P. Ashwin, G. Huguet, T. M. Seara and J. Rankin,
"The uncoupling limit of identical Hopf bifurcations with an application to perceptual
bistability", Journal of Mathematical Neuroscience 9 (2019), article 7,
https://doi.org/10.1186/s13408-019-0075-2, Eqs. (1)–(3), (14)–(17), (21)–(23) and Lemma 1. -/
public theorem_wanted invariant_torus_and_saddle_cycles_persist
    (lam ω : ℝ) (α : ℂ) (a : Fin 4 → ℂ) (b : Fin 4 → Fin 4 → Fin 4 → ℂ)
    (hlam : 0 < lam) (hα : α.re < 0) (hfrequency : ω - α.im * lam / α.re ≠ 0) :
    ∃ ε₀ > 0, ∃ f : ℝ → PhaseSpace → PhaseSpace,
      ∃ γ : ℝ → Fin 2 → ℝ → PhaseSpace,
        (∀ ε ∈ Set.Icc 0 ε₀,
          IsTorusEmbedding (f ε) ∧
          IsStableInvariant (field lam ω α a b ε) ((f ε) '' unitTorus) ∧
          (∀ j : Fin 2, IsSaddleCycle (field lam ω α a b ε) (γ ε j)) ∧
          Set.range (γ ε 0) ≠ Set.range (γ ε 1)) ∧
        (f 0 = baseEmbedding lam α) ∧
        (∀ j : Fin 2, Set.range (γ 0 j) = baseSaddle lam α j) ∧
        (∀ η > 0, ∃ δ > 0, ∀ ε ∈ Set.Icc 0 ε₀, ε < δ →
          C1Within (f ε) (baseEmbedding lam α) η ∧
            ∀ j : Fin 2,
              hausdorffDist (Set.range (γ ε j)) (baseSaddle lam α j) < η)

end WantedExt.Biology.HopfTorusPersistenceWanted
