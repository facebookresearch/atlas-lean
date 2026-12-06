/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Physlib.Mathematics.Calculus.Divergence

/-! # Grindrod's two-species fitness-gradient dispersal model -/

@[expose] public section

namespace WantedExt.Biology.GrindrodFitnessGradientWanted

open MeasureTheory
open scoped Topology InnerProductSpace

/-- The ambient space of the model, the Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Parameters of the model for species $i$ (index `0` is species 1, index `1` is species 2):
$r_i$, $\delta_i$, $\varepsilon_i$, the resource $A_i(x)$, the hazard $d_i(x)$, and the
coefficients $a_i$ of $u_1$ and $b_i$ of $u_2$ in the fecundity. -/
structure Parameters where
  r : Fin 2 → ℝ
  δ : Fin 2 → ℝ
  ε : Fin 2 → ℝ
  A : Fin 2 → Plane → ℝ
  d : Fin 2 → Plane → ℝ
  a : Fin 2 → ℝ
  b : Fin 2 → ℝ

/-- For each $i$: $r_i \ge 0$, $0 < \delta_i < 1$, $\varepsilon_i \ge 0$, and $A_i(x) \ge 0$,
$d_i(x) \ge 0$ on $\Omega$; $a_1 > 0$ and $b_2 > 0$; $a_2$ and $b_1$ are unrestricted. -/
def AdmissibleParameters (Ω : Set Plane) (p : Parameters) : Prop :=
  (∀ i, 0 ≤ p.r i ∧ 0 < p.δ i ∧ p.δ i < 1 ∧ 0 ≤ p.ε i) ∧
  (∀ i x, x ∈ Ω → 0 ≤ p.A i x ∧ 0 ≤ p.d i x) ∧
  0 < p.a 0 ∧ 0 < p.b 1

/-- $E_i(t, x) = A_i(x) - a_i u_1(t, x) - b_i u_2(t, x) - d_i(x)$, the projected net rate of
reproduction of species $i$. -/
def fecundity (p : Parameters) (u : Fin 2 → ℝ → Plane → ℝ)
    (i : Fin 2) (t : ℝ) (x : Plane) : ℝ :=
  p.A i x - p.a i * u 0 t x - p.b i * u 1 t x - p.d i x

/-- A local regular defining function gives the outward unit normal on a $C^1$ boundary. -/
def HasOutwardNormal (Ω : Set Plane) (n : Plane → Plane) : Prop :=
  ∀ x ∈ frontier Ω, ∃ ρ : Plane → ℝ,
    ContDiffAt ℝ 1 ρ x ∧ ρ x = 0 ∧ gradient ρ x ≠ 0 ∧
    (∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0) ∧
    n x = ‖gradient ρ x‖⁻¹ • gradient ρ x

/-- The flux vector $\delta_i \nabla u_i - u_i w_i$ of species $i$, with the sign used in the
no-flux condition. -/
noncomputable def flux (p : Parameters) (u : Fin 2 → ℝ → Plane → ℝ)
    (w : Fin 2 → ℝ → Plane → Plane) (i : Fin 2) (t : ℝ) (x : Plane) : Plane :=
  p.δ i • gradient (u i t) x - u i t x • w i t x

/-- Explicit analytic hypotheses for population balance: integrability on $\Omega$ of $u_i$,
$r_i u_i E_i$, $\Delta u_i$ and $\nabla \cdot (u_i w_i)$, differentiation under the integral,
and the Gauss–Green identity for the transport flux. The measure `σ` is the
boundary measure in that identity. -/
def BalanceHypotheses (Ω : Set Plane) (n : Plane → Plane) (σ : Measure Plane)
    (p : Parameters) (u : Fin 2 → ℝ → Plane → ℝ)
    (w : Fin 2 → ℝ → Plane → Plane) (i : Fin 2) (t : ℝ) : Prop :=
  IntegrableOn (u i t) Ω ∧
  IntegrableOn (fun x => p.r i * u i t x * fecundity p u i t x) Ω ∧
  IntegrableOn (Laplacian.laplacian (u i t)) Ω ∧
  IntegrableOn (divergence ℝ (fun x => u i t x • w i t x)) Ω ∧
  HasDerivAt (fun s => ∫ x in Ω, u i s x)
    (∫ x in Ω, deriv (fun s => u i s x) t) t ∧
  (∫ x in Ω, divergence ℝ (flux p u w i t) x) =
    ∫ x in frontier Ω, ⟪n x, flux p u w i t x⟫_ℝ ∂σ

/-- The three interaction types: competition, intraguild (generalist) predation, and
predator–prey. -/
inductive InteractionType
  | competition
  | intraguildPredation
  | predatorPrey

/-- $A_1 > 0$ on $\Omega$ and $a_1, b_1, b_2 > 0$, and: competition, $A_2 > 0$ on $\Omega$ and
$a_2 > 0$; intraguild predation, $A_2 > 0$ on $\Omega$ and $a_2 < 0$; predator–prey, $A_2 = 0$ on
$\Omega$ and $a_2 < 0$. -/
def HasInteractionType (Ω : Set Plane) (p : Parameters) (k : InteractionType) : Prop :=
  (∀ x ∈ Ω, 0 < p.A 0 x) ∧ 0 < p.a 0 ∧ 0 < p.b 0 ∧ 0 < p.b 1 ∧
  match k with
  | .competition => (∀ x ∈ Ω, 0 < p.A 1 x) ∧ 0 < p.a 1
  | .intraguildPredation => (∀ x ∈ Ω, 0 < p.A 1 x) ∧ p.a 1 < 0
  | .predatorPrey => (∀ x ∈ Ω, p.A 1 x = 0) ∧ p.a 1 < 0

/-- Classical formulation of Grindrod's two-species fitness-gradient dispersal model and its
refinements. Nonnegative densities satisfy reaction–diffusion–advection, with velocities equal
to the gradients of potentials solving `-εᵢ Δφᵢ + φᵢ = Eᵢ`. Positive `εᵢ` gives the elliptic
smoothing relation; zero `εᵢ` gives `φᵢ = Eᵢ` and the actual fecundity gradient as velocity.
Homogeneous Neumann conditions imply zero transport flux. With `BalanceHypotheses`, only the
reaction term changes the spatial integral of each density. The three interaction types are
classified under positive `A₁`, `a₁`, `b₁`, and `b₂`.

The classical interpretation uses spatial C² extensions to the closure of a bounded open connected
nonempty domain, with a $C^1$ boundary and outward normal. Population balance is conditional on the
explicit integral and Gauss–Green hypotheses, rather than an unconditional PDE regularity claim.
This statement assumes the model equations and asserts their refinements; it asserts neither
existence nor uniqueness of solutions.

Source: L. Kurowski, A. L. Krause, H. Mizuguchi, P. Grindrod, and R. A. Van Gorder,
"Two-species migration and clustering in two-dimensional domains", Bulletin of Mathematical
Biology 79 (2017), 2302–2333, https://doi.org/10.1007/s11538-017-0331-0. -/
public theorem_wanted grindrodFitnessGradientDispersal
    (Ω : Set Plane) (n : Plane → Plane) (p : Parameters)
    (u φ : Fin 2 → ℝ → Plane → ℝ) (w : Fin 2 → ℝ → Plane → Plane)
    (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (hn : HasOutwardNormal Ω n)
    (hp : AdmissibleParameters Ω p)
    (hu : ∀ i t x, 0 < t → x ∈ closure Ω → 0 ≤ u i t x)
    (hregularity : ∀ i t x, 0 < t → x ∈ closure Ω →
      ContDiffAt ℝ 2 (u i t) x ∧ ContDiffAt ℝ 2 (φ i t) x)
    (hvelocity : ∀ i t x, 0 < t → x ∈ closure Ω →
      HasGradientAt (φ i t) (w i t x) x)
    (hpopulation : ∀ i t x, 0 < t → x ∈ Ω →
      HasDerivAt (fun s => u i s x)
        (p.r i * u i t x * fecundity p u i t x +
          p.δ i * Laplacian.laplacian (u i t) x -
          divergence ℝ (fun y => u i t y • w i t y) x) t)
    (hsmoothing : ∀ i t x, 0 < t → x ∈ Ω →
      -p.ε i * Laplacian.laplacian (φ i t) x + φ i t x = fecundity p u i t x)
    (hneumann : ∀ i t x, 0 < t → x ∈ frontier Ω →
      ⟪n x, gradient (u i t) x⟫_ℝ = 0 ∧ ⟪n x, gradient (φ i t) x⟫_ℝ = 0) :
    (∀ i t x, 0 < t → x ∈ Ω → 0 < p.ε i →
      -p.ε i * Laplacian.laplacian (φ i t) x + φ i t x = fecundity p u i t x) ∧
    (∀ i t x, 0 < t → x ∈ Ω → p.ε i = 0 →
      φ i t x = fecundity p u i t x ∧
      HasGradientAt (fecundity p u i t) (w i t x) x ∧
      w i t x = gradient (fecundity p u i t) x) ∧
    (∀ i t x, 0 < t → x ∈ frontier Ω → ⟪n x, flux p u w i t x⟫_ℝ = 0) ∧
    (∀ (σ : Measure Plane) i t, 0 < t → BalanceHypotheses Ω n σ p u w i t →
      HasDerivAt (fun s => ∫ x in Ω, u i s x)
        (∫ x in Ω, p.r i * u i t x * fecundity p u i t x) t) ∧
    (((∀ x ∈ Ω, 0 < p.A 0 x) ∧ 0 < p.a 0 ∧ 0 < p.b 0 ∧ 0 < p.b 1) →
      (HasInteractionType Ω p .competition ↔
        (∀ x ∈ Ω, 0 < p.A 1 x) ∧ 0 < p.a 1) ∧
      (HasInteractionType Ω p .intraguildPredation ↔
        (∀ x ∈ Ω, 0 < p.A 1 x) ∧ p.a 1 < 0) ∧
      (HasInteractionType Ω p .predatorPrey ↔
        (∀ x ∈ Ω, p.A 1 x = 0) ∧ p.a 1 < 0))

end WantedExt.Biology.GrindrodFitnessGradientWanted
