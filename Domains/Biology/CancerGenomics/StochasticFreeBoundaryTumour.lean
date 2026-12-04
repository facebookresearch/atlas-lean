/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Stochastic free-boundary tumour model with drug and nutrient control

The radially symmetric multicellular tumour spheroid of Esmaili, Eslahchi and Torres: a ball of
radius `R(t)` in `ℝ³` holds proliferating, quiescent and dead cells with densities `P`, `Q`, `D`
and total density `N`, moving with a radial velocity field; a nutrient of concentration `C` and a
drug of concentration `W` diffuse in it and are consumed by the living cells. After the change of
variables `ρ = r / R(t)`, `τ = ∫₀ᵗ R(s)⁻² ds`, `η(τ) = R(t)` to the fixed unit ball, multiplicative
noise driven by Brownian motions `B₀, …, B_m` is added to every equation, and the nutrient and
drug are controlled by interior sources `u₁`, `u₂` and by boundary supplies `c̄`, `w̄`.

This file proves the model's directly checkable structure: the reaction terms and the cell balance
that gives the velocity divergence; the radial velocity and the transport velocity with their
boundary values; the free-boundary law under the change of variables; the pathwise exponential
transformation of multiplicative noise and the Itô correction, independent and correlated; the
admissible control sets, the clipping operators `𝓕ᵢ` of the projection formulas and their
characterization by a variational inequality; the cost functional; the small-horizon iteration
estimate and the contraction behind uniqueness of the optimal control; and the passage from
pathwise optimality to the expected cost. It also defines the pathwise solutions of the controlled
state system and of the adjoint system on which the deferred existence, uniqueness and optimality
statements are made.

## References

* S. Esmaili, M. R. Eslahchi and D. F. M. Torres, "Optimal control for a nonlinear stochastic PDE
  model of cancer growth", *Optimization* 73 (2024), no. 9, 2745–2789,
  <https://doi.org/10.1080/02331934.2023.2232141>; preprint arXiv:2307.09574, whose section and
  equation numbers are used here.
-/

open MeasureTheory Set Real Filter Topology

@[expose] public section

namespace Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumour

noncomputable section

/-! ## Rates and reaction terms -/

/-- **Rate functions of the controlled tumour spheroid model.** The nutrient-dependent and
drug-dependent rates of Section 3 of Esmaili, Eslahchi and Torres: `K₁(c)`, `K₂(c)` are the
nutrient consumption rates of proliferating and quiescent cells, `K₃(w)`, `K₄(w)` their drug
consumption rates, `K_B(c)` the mitosis rate, `K_A(c)`, `K_D(c)` the death rates of proliferating
and quiescent cells, `K_P(c)` the rate at which quiescent cells become proliferating, `K_Q(c)` the
rate at which proliferating cells become quiescent, `G₁(w)`, `G₂(w)` the drug kill rates of
proliferating and quiescent cells, `K_R` the constant removal rate of dead cells, and `N > 0` the
constant total cell density `P + Q + D = N` of the deterministic model. Smoothness of the rates
(Assumption 3.1 A) is a hypothesis of the theorems that need it.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (2)–(10) and the description of the rates after them. -/
structure Rates where
  /-- Nutrient consumption rate `K₁(c)` of proliferating cells. -/
  K₁ : ℝ → ℝ
  /-- Nutrient consumption rate `K₂(c)` of quiescent cells. -/
  K₂ : ℝ → ℝ
  /-- Drug consumption rate `K₃(w)` of proliferating cells. -/
  K₃ : ℝ → ℝ
  /-- Drug consumption rate `K₄(w)` of quiescent cells. -/
  K₄ : ℝ → ℝ
  /-- Death rate `K_A(c)` of proliferating cells. -/
  KA : ℝ → ℝ
  /-- Mitosis rate `K_B(c)` of proliferating cells. -/
  KB : ℝ → ℝ
  /-- Death rate `K_D(c)` of quiescent cells. -/
  KD : ℝ → ℝ
  /-- Transfer rate `K_P(c)` from quiescent to proliferating cells. -/
  KP : ℝ → ℝ
  /-- Transfer rate `K_Q(c)` from proliferating to quiescent cells. -/
  KQ : ℝ → ℝ
  /-- Drug kill rate `G₁(w)` of proliferating cells. -/
  G₁ : ℝ → ℝ
  /-- Drug kill rate `G₂(w)` of quiescent cells. -/
  G₂ : ℝ → ℝ
  /-- Constant removal rate `K_R` of dead cells. -/
  KR : ℝ
  /-- Constant total cell density `N`. -/
  N : ℝ
  /-- The total cell density is positive. -/
  N_pos : 0 < N

namespace Rates

variable (M : Rates)

/-- **Nutrient consumption term.** `f(c, p, q) = K₁(c) p + K₂(c) q`, the rate at which
proliferating cells (density `p`) and quiescent cells (density `q`) consume nutrient at
concentration `c`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, definition of `f` after equation (27). -/
def nutrientUptake (c p q : ℝ) : ℝ := M.K₁ c * p + M.K₂ c * q

/-- **Drug consumption term.** `g(w, p, q) = K₃(w) p + K₄(w) q`, the rate at which proliferating
cells (density `p`) and quiescent cells (density `q`) consume drug at concentration `w`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, definition of `g` after equation (27). -/
def drugUptake (w p q : ℝ) : ℝ := M.K₃ w * p + M.K₄ w * q

/-- **Volume source of the cell velocity.** `h(c, p, a) = (K_B(c) p - K_R a) / N`, the divergence
of the cell velocity: newborn proliferating cells (density `p`) add volume and removed dead cells
(density `a`) free it, per unit total density `N > 0`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equation (12) and definition of `h` after equation (27). -/
def volumeSource (c p a : ℝ) : ℝ := (M.KB c * p - M.KR * a) / M.N

/-- **Net growth term of proliferating cells.**
`G₁(η, c, w, p, q, a) = η² (g₁₁ p + g₁₂ q + g₁₃ a)` with
`g₁₁ = K_B(c) - K_Q(c) - K_A(c) - G₁(w) - h(c, p, a)`, `g₁₂ = K_P(c)` and `g₁₃ = 0`, where `h` is
the volume source; `η` is the tumour radius, whose square rescales time on the fixed ball.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, definitions of `gᵢⱼ` after equation (27), and equations (37)–(39). -/
def proliferatingGrowth (η c w p q a : ℝ) : ℝ :=
  η ^ 2 * ((M.KB c - M.KQ c - M.KA c - M.G₁ w - M.volumeSource c p a) * p + M.KP c * q)

/-- **Net growth term of quiescent cells.**
`G₂(η, c, w, p, q, a) = η² (g₂₁ p + g₂₂ q + g₂₃ a)` with `g₂₁ = K_Q(c)`,
`g₂₂ = -(K_P(c) + K_D(c) + G₂(w)) - h(c, p, a)` and `g₂₃ = 0`, where `h` is the volume source.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, definitions of `gᵢⱼ` after equation (27), and equations (37)–(39). -/
def quiescentGrowth (η c w p q a : ℝ) : ℝ :=
  η ^ 2 * (M.KQ c * p + (-(M.KP c + M.KD c + M.G₂ w) - M.volumeSource c p a) * q)

/-- **Net growth term of dead cells.**
`G₃(η, c, w, p, q, a) = η² (g₃₁ p + g₃₂ q + g₃₃ a)` with `g₃₁ = K_A(c) + G₁(w)`,
`g₃₂ = K_D(c) + G₂(w)` and `g₃₃ = -K_R - h(c, p, a)`, where `h` is the volume source.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, definitions of `gᵢⱼ` after equation (27), and equations (37)–(39). -/
def deadGrowth (η c w p q a : ℝ) : ℝ :=
  η ^ 2 * ((M.KA c + M.G₁ w) * p + (M.KD c + M.G₂ w) * q + (-M.KR - M.volumeSource c p a) * a)

/-- **Cell balance of the deterministic transport equations.** The right-hand sides of the
transport equations for the proliferating, quiescent and dead densities `P`, `Q`, `D`,
`[K_B - K_Q - K_A - G₁] P + K_P Q`, `K_Q P - [K_P + K_D + G₂] Q` and
`[K_A + G₁] P + [K_D + G₂] Q - K_R D` (rates at `c` and `w`), add up to `K_B(c) P - K_R D`: the
transfer and death terms cancel, which with `P + Q + D = N` gives
`div v = (K_B(c) P - K_R D) / N`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (6)–(9) and (12). -/
theorem cellBalance (c w P Q D : ℝ) :
    ((M.KB c - M.KQ c - M.KA c - M.G₁ w) * P + M.KP c * Q) +
        (M.KQ c * P - (M.KP c + M.KD c + M.G₂ w) * Q) +
        ((M.KA c + M.G₁ w) * P + (M.KD c + M.G₂ w) * Q - M.KR * D) =
      M.KB c * P - M.KR * D := by
  ring

/-- **Volume source times total density.** For the total density `N > 0`,
`N · h(c, p, a) = K_B(c) p - K_R a`: the velocity divergence `h` of the radial model is the cell
balance divided by `N`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equation (12). -/
theorem N_mul_volumeSource (c p a : ℝ) : M.N * M.volumeSource c p a = M.KB c * p - M.KR * a := by
  have := M.N_pos.ne'
  unfold volumeSource
  field_simp

/-- **Sum of the stochastic transport growth terms.** For all `η, c, w, p, q, a`,
`G₁ + G₂ + G₃ = η² h(c, p, a) (N - (p + q + a))`, where `G₁`, `G₂`, `G₃` are the net growth terms
of proliferating, quiescent and dead cells and `h` is the volume source: the growth terms balance
exactly when the densities add up to the total density `N`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, definitions of `gᵢⱼ` after equation (27), and equations (37)–(39). -/
theorem growth_sum (η c w p q a : ℝ) :
    M.proliferatingGrowth η c w p q a + M.quiescentGrowth η c w p q a + M.deadGrowth η c w p q a =
      η ^ 2 * M.volumeSource c p a * (M.N - (p + q + a)) := by
  have h := M.N_mul_volumeSource c p a
  unfold proliferatingGrowth quiescentGrowth deadGrowth
  linear_combination (-η ^ 2) * h

/-- **Growth terms balance at total density `N`.** If `p + q + a = N`, then the net growth terms
of proliferating, quiescent and dead cells add up to `0`: `G₁ + G₂ + G₃ = 0`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equation (12), the definitions after equation (27), and equations
(37)–(39). -/
theorem growth_sum_eq_zero {η c w p q a : ℝ} (h : p + q + a = M.N) :
    M.proliferatingGrowth η c w p q a + M.quiescentGrowth η c w p q a +
      M.deadGrowth η c w p q a = 0 := by
  rw [growth_sum, h, sub_self, mul_zero]

end Rates

/-! ## Velocity fields on the fixed ball -/

/-- **Radial velocity on the fixed ball.** For a radius `η` and a volume source `H(ρ)` on the unit
ball, `u(ρ) = η² ρ⁻² ∫₀^ρ s² H(s) ds`, the solution of `ρ⁻² ∂_ρ(ρ² u) = η² H`, `u(0) = 0`. At
`ρ = 0` the formula gives `0` (Lean's `0⁻¹ = 0`), the boundary value `u(0) = 0`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (24)–(25) and (41). -/
def radialVelocity (η : ℝ) (H : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  η ^ 2 * (ρ ^ 2)⁻¹ * ∫ s in (0 : ℝ)..ρ, s ^ 2 * H s

/-- **Radial velocity vanishes at the centre.** `u(0) = 0` for the radial velocity
`u(ρ) = η² ρ⁻² ∫₀^ρ s² H(s) ds`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (24)–(25) and (41). -/
theorem radialVelocity_zero (η : ℝ) (H : ℝ → ℝ) : radialVelocity η H 0 = 0 := by
  simp [radialVelocity]

/-- **Flux form of the radial velocity.** For every `ρ`, `ρ² u(ρ) = η² ∫₀^ρ s² H(s) ds`, where
`u(ρ) = η² ρ⁻² ∫₀^ρ s² H(s) ds` is the radial velocity (both sides vanish at `ρ = 0`).

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (24)–(25) and (41). -/
theorem sq_mul_radialVelocity (η : ℝ) (H : ℝ → ℝ) (ρ : ℝ) :
    ρ ^ 2 * radialVelocity η H ρ = η ^ 2 * ∫ s in (0 : ℝ)..ρ, s ^ 2 * H s := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  · unfold radialVelocity
    field_simp

/-- **The radial velocity solves the divergence equation.** For a continuous volume source `H`
and every `ρ`, the flux `ρ² u(ρ)` of the radial velocity `u(ρ) = η² ρ⁻² ∫₀^ρ s² H(s) ds` has
derivative `η² ρ² H(ρ)`; for `ρ ≠ 0` this is `ρ⁻² ∂_ρ(ρ² u) = η² H(ρ)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (24)–(25) and (41). -/
theorem hasDerivAt_sq_mul_radialVelocity (η : ℝ) {H : ℝ → ℝ} (hH : Continuous H) (ρ : ℝ) :
    HasDerivAt (fun r => r ^ 2 * radialVelocity η H r) (η ^ 2 * (ρ ^ 2 * H ρ)) ρ := by
  have hc : Continuous fun s : ℝ => s ^ 2 * H s := by fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 ρ)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  simp_rw [sq_mul_radialVelocity]
  exact hd.const_mul _

/-- **Transport velocity on the fixed ball.** `v(ρ) = u(ρ) - ρ u(1)`, the velocity of cells
relative to the rescaled ball, for a radial velocity `u`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (24)–(25) and (41). -/
def transportVelocity (u : ℝ → ℝ) (ρ : ℝ) : ℝ := u ρ - ρ * u 1

/-- **Transport velocity vanishes on the boundary sphere.** `v(1) = u(1) - u(1) = 0` for the
transport velocity `v(ρ) = u(ρ) - ρ u(1)`: no cell crosses the moving boundary.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (24)–(25) and (41). -/
theorem transportVelocity_one (u : ℝ → ℝ) : transportVelocity u 1 = 0 := by
  simp [transportVelocity]

/-- **Transport velocity vanishes at the centre.** If `u(0) = 0`, then the transport velocity
`v(ρ) = u(ρ) - ρ u(1)` has `v(0) = 0`; with `v(1) = 0` these are the boundary values of the
characteristic speed required in the transport lemmas (Lemmas 2.3 and 3.2).

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Lemmas 2.3 and 3.2 and equation (41). -/
theorem transportVelocity_zero {u : ℝ → ℝ} (hu : u 0 = 0) : transportVelocity u 0 = 0 := by
  simp [transportVelocity, hu]

/-! ## The change of variables to the fixed ball -/

/-- **Rescaled time.** `τ(t) = ∫₀ᵗ R(s)⁻² ds` for a tumour radius `R`, the time variable of the
fixed-ball formulation.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equation (28). -/
def rescaledTime (R : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (R s ^ 2)⁻¹

/-- **Derivative of the rescaled time.** If the radius `R` is continuous and never zero, then the
rescaled time `τ(t) = ∫₀ᵗ R(s)⁻² ds` has derivative `R(t)⁻²` at every `t`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equation (28). -/
theorem hasDerivAt_rescaledTime {R : ℝ → ℝ} (hR : Continuous R) (hne : ∀ t, R t ≠ 0) (t : ℝ) :
    HasDerivAt (rescaledTime R) ((R t ^ 2)⁻¹) t := by
  have hc : Continuous fun s => (R s ^ 2)⁻¹ :=
    (hR.pow 2).inv₀ fun s => pow_ne_zero _ (hne s)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- **The rescaled time is strictly increasing.** If the radius `R` is continuous and never zero,
then `τ(t) = ∫₀ᵗ R(s)⁻² ds` is strictly increasing, so it is a valid new time variable.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equation (28). -/
theorem strictMono_rescaledTime {R : ℝ → ℝ} (hR : Continuous R) (hne : ∀ t, R t ≠ 0) :
    StrictMono (rescaledTime R) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_rescaledTime hR hne) fun t => by
    have := hne t
    positivity

/-- **Free-boundary law under the change of variables.** Let `R(t) = η(τ(t))` for all `t`, where
the rescaled time `τ` has derivative `R(t)⁻²` at `t` and the rescaled radius `η` satisfies
`dη/dτ = η u(1, τ)` at `τ(t)`, with `U = u(1, τ(t))`. If `R(t) ≠ 0`, then `R'(t) = U / R(t)`;
since the rescaled velocity is `u(1, τ) = R(t) v̇(R(t), t)`, this is the free-boundary condition
`R'(t) = v̇(R(t), t)` of the moving-domain model.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (26), (28)–(29) and (41). -/
theorem hasDerivAt_radius {R η τ : ℝ → ℝ} {U t : ℝ} (hRη : ∀ s, R s = η (τ s))
    (hτ : HasDerivAt τ ((R t ^ 2)⁻¹) t) (hη : HasDerivAt η (η (τ t) * U) (τ t)) (hR : R t ≠ 0) :
    HasDerivAt R (U / R t) t := by
  have key : η (τ t) * U * (R t ^ 2)⁻¹ = U / R t := by
    rw [← hRη t]
    field_simp
  have hcomp := hη.comp t hτ
  rw [key] at hcomp
  rwa [show η ∘ τ = R from funext fun s => (hRη s).symm] at hcomp

/-! ## Multiplicative noise and its pathwise transformation -/

/-- **Noise exponent.** For noise coefficients `k₀(ρ), …, k_m(ρ)` (`k : Fin (m + 1) → ℝ → ℝ`) and
a sample path `B(τ) = (B₀(τ), …, B_m(τ))` of the driving Brownian motions,
`X(ρ, τ) = ∑ᵢ kᵢ(ρ) Bᵢ(τ)`. A field `Y` with multiplicative noise `Y ∑ᵢ kᵢ dBᵢ` is written
`Y = e^{X} 𝔜`, which turns its stochastic equation into a random equation for `𝔜` along the path.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Lemmas 3.1 and 3.2 and their proofs in the Appendix. -/
def noiseExponent {m : ℕ} (k : Fin (m + 1) → ℝ → ℝ) (B : ℝ → Fin (m + 1) → ℝ) (ρ τ : ℝ) : ℝ :=
  ∑ i, k i ρ * B τ i

/-- **Itô correction of independent multiplicative noise.** `(1/2) ∑ᵢ kᵢ(ρ)²` for noise
coefficients `k₀, …, k_m` and independent Brownian motions `B₀, …, B_m`: the drift that the
transformation `Y = e^{∑ᵢ kᵢ Bᵢ} 𝔜` removes, from `d⟨∑ᵢ kᵢ Bᵢ⟩ = ∑ᵢ kᵢ² dτ`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, proofs of Lemmas 3.1 and 3.2 in the Appendix, equation (A7). -/
def itoCorrection {m : ℕ} (k : Fin (m + 1) → ℝ → ℝ) (ρ : ℝ) : ℝ := (∑ i, k i ρ ^ 2) / 2

/-- **Itô correction of correlated multiplicative noise.** `(1/2) ∑ᵢ ∑ⱼ kᵢ(ρ) kⱼ(ρ) Cᵢⱼ` for noise
coefficients `k₀, …, k_m` and Brownian motions with correlation matrix `C`, `dBᵢ dBⱼ = Cᵢⱼ dτ`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.6, equations (90)–(92). -/
def correlatedItoCorrection {m : ℕ} (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (k : Fin (m + 1) → ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (∑ i, ∑ j, k i ρ * k j ρ * C i j) / 2

/-- **Uncorrelated noise recovers the independent Itô correction.** With the identity correlation
matrix, `(1/2) ∑ᵢ ∑ⱼ kᵢ kⱼ δᵢⱼ = (1/2) ∑ᵢ kᵢ²`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.6 with `ρᵢⱼ = δᵢⱼ`. -/
theorem correlatedItoCorrection_one {m : ℕ} (k : Fin (m + 1) → ℝ → ℝ) (ρ : ℝ) :
    correlatedItoCorrection 1 k ρ = itoCorrection k ρ := by
  simp [correlatedItoCorrection, itoCorrection, Matrix.one_apply, sq]

/-- **The correlated Itô correction is nonnegative.** For a positive semidefinite correlation
matrix `C`, `(1/2) ∑ᵢ ∑ⱼ kᵢ(ρ) kⱼ(ρ) Cᵢⱼ ≥ 0`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.6, equations (90)–(92). -/
theorem correlatedItoCorrection_nonneg {m : ℕ} {C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hC : C.PosSemidef) (k : Fin (m + 1) → ℝ → ℝ) (ρ : ℝ) :
    0 ≤ correlatedItoCorrection C k ρ := by
  have h := hC.dotProduct_mulVec_nonneg fun i => k i ρ
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at h
  unfold correlatedItoCorrection
  apply div_nonneg _ zero_le_two
  calc (0 : ℝ) ≤ _ := h
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring

/-- **The noise exponent vanishes at the start.** If the path starts at `B(0) = 0`, then
`X(ρ, 0) = ∑ᵢ kᵢ(ρ) Bᵢ(0) = 0`, so `Y(ρ, 0) = 𝔜(ρ, 0)`: initial data are unchanged by the
transformation.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, proof of Lemma 3.1 in the Appendix. -/
theorem noiseExponent_initial {m : ℕ} (k : Fin (m + 1) → ℝ → ℝ) {B : ℝ → Fin (m + 1) → ℝ}
    (hB : B 0 = 0) (ρ : ℝ) : noiseExponent k B ρ 0 = 0 := by
  simp [noiseExponent, hB]

/-- **The noise exponent vanishes on the boundary sphere.** If every noise coefficient vanishes
at `ρ = 1` (Assumption 3.1 D, `kᵢ(1) = 0`), then `X(1, τ) = 0` for every `τ`, so
`Y(1, τ) = 𝔜(1, τ)`: Dirichlet boundary data are unchanged by the transformation.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Assumption 3.1 D and proof of Lemma 3.1 in the Appendix. -/
theorem noiseExponent_boundary {m : ℕ} {k : Fin (m + 1) → ℝ → ℝ} (hk : ∀ i, k i 1 = 0)
    (B : ℝ → Fin (m + 1) → ℝ) (τ : ℝ) : noiseExponent k B 1 τ = 0 := by
  simp [noiseExponent, hk]

/-- **The transformation keeps the zero-flux condition at the centre.** If every noise
coefficient has `kᵢ'(0) = 0` (Assumption 3.1 D) and `ρ ↦ 𝔜(ρ)` has derivative `d` at `0`, then
`ρ ↦ e^{X(ρ, τ)} 𝔜(ρ)` has derivative `e^{X(0, τ)} d` at `0`, with `X(ρ, τ) = ∑ᵢ kᵢ(ρ) Bᵢ(τ)`; in
particular `∂_ρ Y(0, τ) = 0` exactly when `∂_ρ 𝔜(0, τ) = 0`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Assumption 3.1 D and proof of Lemma 3.1 in the Appendix. -/
theorem hasDerivAt_exp_noiseExponent_mul_zero {m : ℕ} {k : Fin (m + 1) → ℝ → ℝ}
    (hk : ∀ i, HasDerivAt (k i) 0 0) (B : ℝ → Fin (m + 1) → ℝ) (τ : ℝ) {Y : ℝ → ℝ} {d : ℝ}
    (hY : HasDerivAt Y d 0) :
    HasDerivAt (fun ρ => Real.exp (noiseExponent k B ρ τ) * Y ρ)
      (Real.exp (noiseExponent k B 0 τ) * d) 0 := by
  have hX : HasDerivAt (fun ρ => noiseExponent k B ρ τ) 0 0 := by
    unfold noiseExponent
    have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hk i).mul_const (B τ i)
    simpa using this
  have := hX.exp.fun_mul hY
  simpa using this

/-! ## Clipping operators and the projection formulas -/

/-- **Clipping operator.** `𝓕(x) = max lo (min x hi)`, the projection of `x` onto `[lo, hi]`:
`𝓕(x) = lo` for `x < lo`, `x` for `lo ≤ x ≤ hi`, and `hi` for `x > hi` when `lo ≤ hi`. The
projection formulas of the optimal controls apply it pointwise with the admissible bounds
`lᵢ*`, `lᵢ**`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.4, equation (89). -/
def clip (lo hi x : ℝ) : ℝ := max lo (min x hi)

/-- **Clipping lands in the admissible interval.** If `lo ≤ hi`, then
`lo ≤ max lo (min x hi) ≤ hi` for every `x`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.4, equation (89). -/
theorem clip_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clip lo hi x ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

/-- **Clipping below the interval.** If `x < lo`, then `max lo (min x hi) = lo`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.4, equation (89), first case. -/
theorem clip_of_lt {lo hi x : ℝ} (hx : x < lo) : clip lo hi x = lo := by
  simp only [clip]
  exact max_eq_left ((min_le_left _ _).trans hx.le)

/-- **Clipping inside the interval.** If `lo ≤ x ≤ hi`, then `max lo (min x hi) = x`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.4, equation (89), second case. -/
theorem clip_of_mem {lo hi x : ℝ} (hx : x ∈ Icc lo hi) : clip lo hi x = x := by
  simp only [clip, min_eq_left hx.2, max_eq_right hx.1]

/-- **Clipping above the interval.** If `lo ≤ hi < x`, then `max lo (min x hi) = hi`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.4, equation (89), third case. -/
theorem clip_of_gt {lo hi x : ℝ} (hx : hi < x) (h : lo ≤ hi) : clip lo hi x = hi := by
  simp only [clip, min_eq_right hx.le, max_eq_right h]

/-- **Clipping is 1-Lipschitz.** `|𝓕(x) - 𝓕(y)| ≤ |x - y|` for the clipping operator
`𝓕(x) = max lo (min x hi)`, for all bounds `lo`, `hi`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, proof of Theorem 4.5 in the Appendix. -/
theorem abs_clip_sub_clip_le (lo hi x y : ℝ) : |clip lo hi x - clip lo hi y| ≤ |x - y| := by
  unfold clip
  calc |max lo (min x hi) - max lo (min y hi)| ≤ |min x hi - min y hi| := by
        rw [max_comm lo, max_comm lo]
        exact abs_max_sub_max_le_abs _ _ _
    _ ≤ |x - y| := (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

/-- **Variational inequality of the projection.** If `lo ≤ hi` and `y ∈ [lo, hi]`, then
`(x - 𝓕(x)) (y - 𝓕(x)) ≤ 0` for the clipping operator `𝓕(x) = max lo (min x hi)`: `x - 𝓕(x)` lies
in the normal cone of `[lo, hi]` at `𝓕(x)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, proof of Theorem 4.4 in the Appendix (tangent-normal cone argument). -/
theorem clip_variational {lo hi x y : ℝ} (h : lo ≤ hi) (hy : y ∈ Icc lo hi) :
    (x - clip lo hi x) * (y - clip lo hi x) ≤ 0 := by
  obtain ⟨hy₁, hy₂⟩ := hy
  rcases lt_or_ge x lo with hx | hx
  · rw [clip_of_lt hx]
    nlinarith
  rcases le_or_gt x hi with hx' | hx'
  · rw [clip_of_mem ⟨hx, hx'⟩]
    simp
  · rw [clip_of_gt hx' h]
    nlinarith

/-- **The variational inequality characterizes the projection.** If `z ∈ [lo, hi]` and
`(x - z) (y - z) ≤ 0` for every `y ∈ [lo, hi]`, then `z = max lo (min x hi)` is the clipping of
`x`: the normal-cone condition determines the optimal control value uniquely.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, proof of Theorem 4.4 in the Appendix (tangent-normal cone argument). -/
theorem eq_clip_of_variational {lo hi x z : ℝ} (hz : z ∈ Icc lo hi)
    (hvi : ∀ y ∈ Icc lo hi, (x - z) * (y - z) ≤ 0) : z = clip lo hi x := by
  have hle : lo ≤ hi := hz.1.trans hz.2
  have h₁ := hvi _ (clip_mem hle x)
  have h₂ := clip_variational (x := x) hle hz
  nlinarith

/-- **The clipped value minimizes the squared distance.** If `lo ≤ hi` and `y ∈ [lo, hi]`, then
`(𝓕(x) - x)² ≤ (y - x)²` for the clipping operator `𝓕(x) = max lo (min x hi)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.4, equation (89). -/
theorem sq_clip_sub_le {lo hi x y : ℝ} (h : lo ≤ hi) (hy : y ∈ Icc lo hi) :
    (clip lo hi x - x) ^ 2 ≤ (y - x) ^ 2 := by
  have := clip_variational (x := x) h hy
  nlinarith [sq_nonneg (y - clip lo hi x)]

/-- **Gap inequality for an admissible value.** If `lo ≤ hi` and `a ∈ [lo, hi]`, then
`(a - x) (𝓕(x) - a) ≤ -(a - 𝓕(x))²` for the clipping operator `𝓕(x) = max lo (min x hi)`; the
variational inequality `(a - x)(𝓕(x) - a) ≥ 0` therefore forces `a = 𝓕(x)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, proof of Theorem 4.4 in the Appendix. -/
theorem variational_gap {lo hi a x : ℝ} (h : lo ≤ hi) (ha : a ∈ Icc lo hi) :
    (a - x) * (clip lo hi x - a) ≤ -(a - clip lo hi x) ^ 2 := by
  have := clip_variational (x := x) h ha
  nlinarith

/-- **Projection formula from the integrated variational inequality.** Let `μ` be a measure and
`a`, `x`, `lo`, `hi` real functions with `lo ≤ hi` and `a ∈ [lo, hi]` `μ`-almost everywhere, and
let `P = max lo (min x hi)` be the pointwise clipping of `x`. If
`∫ (a - x)(P - a) dμ ≥ 0`, with `(a - x)(P - a)` and `(a - P)²` integrable, then `a = P`
`μ`-almost everywhere. Applied with the `ρ²`-weighted Lebesgue measure on `[0, 1] × [0, T]` and
`x = r₁* - z_c` (or with Lebesgue measure on `[0, T]` and `x = D₁ ∂_ρ z_c(1, ·) + r₃*`), it turns
the first-order condition tested with the admissible control `P` into the projection formula.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, proof of Theorem 4.4 in the Appendix, equation (A22). -/
theorem ae_eq_clip_of_integral_variational {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a x lo hi : α → ℝ} (hle : ∀ᵐ ω ∂μ, lo ω ≤ hi ω) (ha : ∀ᵐ ω ∂μ, a ω ∈ Icc (lo ω) (hi ω))
    (hint : Integrable (fun ω => (a ω - x ω) * (clip (lo ω) (hi ω) (x ω) - a ω)) μ)
    (hsq : Integrable (fun ω => (a ω - clip (lo ω) (hi ω) (x ω)) ^ 2) μ)
    (hvi : 0 ≤ ∫ ω, (a ω - x ω) * (clip (lo ω) (hi ω) (x ω) - a ω) ∂μ) :
    a =ᵐ[μ] fun ω => clip (lo ω) (hi ω) (x ω) := by
  have hmono : ∫ ω, (a ω - clip (lo ω) (hi ω) (x ω)) ^ 2 ∂μ ≤
      -∫ ω, (a ω - x ω) * (clip (lo ω) (hi ω) (x ω) - a ω) ∂μ := by
    rw [← integral_neg]
    refine integral_mono_ae hsq hint.neg ?_
    filter_upwards [hle, ha] with ω h₁ h₂
    have := variational_gap (x := x ω) h₁ h₂
    linarith
  have hzero : ∫ ω, (a ω - clip (lo ω) (hi ω) (x ω)) ^ 2 ∂μ = 0 :=
    le_antisymm (by linarith) (integral_nonneg fun ω => sq_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hsq] at hzero
  filter_upwards [hzero] with ω hω
  simpa [sub_eq_zero] using hω

/-! ## Admissible controls and the cost functional -/

/-- **Rectangle of the fixed-ball variables.** `[0, 1] × [0, T]`, the closed set of
`(ρ, τ)` on which the interior controls, the cell densities and the adjoint states live.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equations (53)–(54). -/
def rectangle (T : ℝ) : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 T

/-- **Admissible interior control set.** For bounds `lo ≤ hi` on `[0, 1] × [0, T]`, the set
`{v ∈ C([0, 1] × [0, T]) : lo ≤ v ≤ hi}` of the nutrient source `u₁` (`𝒞_ad`, bounds `l₁*`,
`l₁**`) and of the drug source `u₂` (`𝒲_ad`, bounds `l₂*`, `l₂**`). A control is a function of
`(ρ, τ)`; only its values on the rectangle matter.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equations (53)–(54). -/
def interiorAdmissible (T : ℝ) (lo hi : ℝ → ℝ → ℝ) : Set (ℝ → ℝ → ℝ) :=
  {v | ContinuousOn (Function.uncurry v) (rectangle T) ∧
    ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc 0 T, lo ρ τ ≤ v ρ τ ∧ v ρ τ ≤ hi ρ τ}

/-- **Admissible boundary control set.** For an exponent `p` and bounds `lo ≤ hi` on `[0, T]`,
the set of `v ∈ C[0, T]` with `v' ∈ Lᵖ[0, T]`, `v(0) = 0` and `lo ≤ v ≤ hi`, for the boundary
nutrient supply `c̄` (`𝒞¹_ad`, bounds `l₃*`, `l₃**`) and the boundary drug supply `w̄` (`𝒲¹_ad`,
bounds `l₄*`, `l₄**`); the source takes `p > 5`. A continuous function with derivative in `Lᵖ` is
encoded as an absolutely continuous function on `[0, T]` whose almost-everywhere derivative is in
`Lᵖ[0, T]`, which is the Sobolev space `W^{1,p}(0, T)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equations (55)–(56). -/
def boundaryAdmissible (T p : ℝ) (lo hi : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {v | ContinuousOn v (Icc 0 T) ∧ AbsolutelyContinuousOnInterval v 0 T ∧
    MemLp (deriv v) (ENNReal.ofReal p) (volume.restrict (Icc 0 T)) ∧ v 0 = 0 ∧
    ∀ τ ∈ Icc 0 T, lo τ ≤ v τ ∧ v τ ≤ hi τ}

/-- **Clipped continuous fields are admissible interior controls.** If `lo`, `hi` and `x` are
continuous on `[0, 1] × [0, T]` and `lo ≤ hi` there, then the pointwise clipping
`(ρ, τ) ↦ max (lo ρ τ) (min (x ρ τ) (hi ρ τ))` belongs to the admissible interior control set:
the right-hand sides of the interior projection formulas are admissible.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equations (53)–(54) and (87), and Remark 4.2. -/
theorem clip_mem_interiorAdmissible {T : ℝ} {lo hi x : ℝ → ℝ → ℝ}
    (hlo : ContinuousOn (Function.uncurry lo) (rectangle T))
    (hhi : ContinuousOn (Function.uncurry hi) (rectangle T))
    (hx : ContinuousOn (Function.uncurry x) (rectangle T))
    (hle : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc 0 T, lo ρ τ ≤ hi ρ τ) :
    (fun ρ τ => clip (lo ρ τ) (hi ρ τ) (x ρ τ)) ∈ interiorAdmissible T lo hi := by
  exact ⟨continuous_max.comp_continuousOn (hlo.prodMk (continuous_min.comp_continuousOn
    (hx.prodMk hhi))), fun ρ hρ τ hτ => clip_mem (hle ρ hρ τ hτ) _⟩

/-- **Continuously differentiable bounded functions are admissible boundary controls.** If
`v : ℝ → ℝ` is `C¹`, `v(0) = 0` and `lo ≤ v ≤ hi` on `[0, T]`, then `v` belongs, for every `p`,
to the admissible boundary control set: it is absolutely continuous on `[0, T]` and its
derivative, continuous on the compact interval, lies in `Lᵖ[0, T]`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equations (55)–(56). -/
theorem mem_boundaryAdmissible_of_contDiff {T p : ℝ} {lo hi v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (h0 : v 0 = 0) (hb : ∀ τ ∈ Icc 0 T, lo τ ≤ v τ ∧ v τ ≤ hi τ) :
    v ∈ boundaryAdmissible T p lo hi := by
  have hd : Continuous (deriv v) := hv.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd.continuousOn (s := Icc 0 T))
  refine ⟨hv.continuous.continuousOn, ?_, ?_, h0, hb⟩
  · apply ContDiffOn.absolutelyContinuousOnInterval
    exact hv.contDiffOn
  · refine MemLp.of_bound hd.aestronglyMeasurable C ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall hC

/-- **Weights and targets of the cost functional.** The penalty weights `λ₁`, `λ₂` of the
proliferating and quiescent densities, the target interior sources `r₁*(ρ, τ)`, `r₂*(ρ, τ)` and
the target boundary supplies `r₃*(τ)`, `r₄*(τ)`; their regularity is a hypothesis of the
theorems that need it.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, cost functional `J` before equation (53). -/
structure CostData where
  /-- Penalty weight `λ₁` of the proliferating density. -/
  penaltyP : ℝ
  /-- Penalty weight `λ₂` of the quiescent density. -/
  penaltyQ : ℝ
  /-- Target interior nutrient source `r₁*(ρ, τ)`. -/
  r₁ : ℝ → ℝ → ℝ
  /-- Target interior drug source `r₂*(ρ, τ)`. -/
  r₂ : ℝ → ℝ → ℝ
  /-- Target boundary nutrient supply `r₃*(τ)`. -/
  r₃ : ℝ → ℝ
  /-- Target boundary drug supply `r₄*(τ)`. -/
  r₄ : ℝ → ℝ

/-- **Cost functional of the tumour control problem.**
`J = ∫₀¹ ∫₀ᵀ ρ² (λ₁ p² + λ₂ q² + (u₁ - r₁*)² + (u₂ - r₂*)²) dτ dρ
  + ∫₀ᵀ ((c̄ - r₃*)² + (w̄ - r₄*)²) dτ`
for proliferating and quiescent densities `p`, `q`, interior controls `u₁`, `u₂` and boundary
controls `c̄`, `w̄`, with the weights and targets of `W`; the integrals are Lebesgue integrals
(`0` for a non-integrable integrand, which does not occur for continuous data).

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, cost functional `J` before equation (53). -/
def cost (W : CostData) (T : ℝ) (p q u₁ u₂ : ℝ → ℝ → ℝ) (cb wb : ℝ → ℝ) : ℝ :=
  (∫ ρ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..T, ρ ^ 2 * (W.penaltyP * p ρ τ ^ 2 +
      W.penaltyQ * q ρ τ ^ 2 + (u₁ ρ τ - W.r₁ ρ τ) ^ 2 + (u₂ ρ τ - W.r₂ ρ τ) ^ 2)) +
    ∫ τ in (0 : ℝ)..T, ((cb τ - W.r₃ τ) ^ 2 + (wb τ - W.r₄ τ) ^ 2)

/-- **The cost is nonnegative for nonnegative weights.** If `λ₁ ≥ 0`, `λ₂ ≥ 0` and `T ≥ 0`, then
the cost functional `J` is nonnegative for all states and controls.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, cost functional `J` before equation (53). -/
theorem cost_nonneg {W : CostData} (h₁ : 0 ≤ W.penaltyP) (h₂ : 0 ≤ W.penaltyQ) {T : ℝ}
    (hT : 0 ≤ T) (p q u₁ u₂ : ℝ → ℝ → ℝ) (cb wb : ℝ → ℝ) : 0 ≤ cost W T p q u₁ u₂ cb wb := by
  unfold cost
  refine add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun ρ _ => ?_)
    (intervalIntegral.integral_nonneg hT fun τ _ => by positivity)
  exact intervalIntegral.integral_nonneg hT fun τ _ => by positivity

/-- **Difference quotient of a quadratic control penalty.** For a control value `a`, a direction
`b`, a step `ε` and a target `r`,
`(a + ε b - r)² - (a - r)² = ε b ((a - r) + (a + ε b - r))`: the expansion of the cost along a
variation `u* + ε u⁰` of the control, whose quotient by `ε` tends to `2 (a - r) b`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, proof of Theorem 4.4 in the Appendix, equation (A19). -/
theorem sq_add_smul_sub_sq (a b ε r : ℝ) :
    (a + ε * b - r) ^ 2 - (a - r) ^ 2 = ε * b * ((a - r) + (a + ε * b - r)) := by
  ring

/-! ## Small horizons and uniqueness of the optimal control -/

/-- **Iterated double-integral estimate on a short horizon.** Let `M₀, M₁, …` be continuous on
`[0, T]` with `M₀ ≤ C` there, `0 ≤ C`, `0 ≤ K`, `0 ≤ T`, and
`M_{n+1}(t) ≤ K ∫ₜᵀ ∫₀ˢ M_n(ξ) dξ ds` for `t ∈ [0, T]`. Then `M_n(t) ≤ C (K T² / 2)ⁿ` on `[0, T]`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Lemma 2.1 and its proof (the bound `M_{n+1} ≤ (K T² / 2) M_n`). -/
theorem iterate_le_of_double_integral {M : ℕ → ℝ → ℝ} {K T C : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hcont : ∀ n, ContinuousOn (M n) (Icc 0 T)) (h0 : ∀ t ∈ Icc 0 T, M 0 t ≤ C)
    (hstep : ∀ n, ∀ t ∈ Icc 0 T,
      M (n + 1) t ≤ K * ∫ s in t..T, ∫ ξ in (0 : ℝ)..s, M n ξ) :
    ∀ n, ∀ t ∈ Icc 0 T, M n t ≤ C * (K * T ^ 2 / 2) ^ n := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro t ht
    set q := K * T ^ 2 / 2
    have hq : 0 ≤ q := by positivity
    have hint : ∀ s ∈ Icc 0 T, IntervalIntegrable (M n) volume 0 s := fun s hs =>
      ((hcont n).mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have hinner : ∀ s ∈ Icc 0 T, ∫ ξ in (0 : ℝ)..s, M n ξ ≤ C * q ^ n * s := by
      intro s hs
      calc ∫ ξ in (0 : ℝ)..s, M n ξ ≤ ∫ ξ in (0 : ℝ)..s, C * q ^ n :=
            intervalIntegral.integral_mono_on hs.1 (hint s hs) intervalIntegrable_const
              fun ξ hξ => ih ξ ⟨hξ.1, hξ.2.trans hs.2⟩
        _ = C * q ^ n * s := by simp; ring
    have hprim : ContinuousOn (fun s => ∫ ξ in (0 : ℝ)..s, M n ξ) (Icc 0 T) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
        (f := M n) (by rw [uIcc_of_le hT]; exact (hcont n).integrableOn_Icc)
      rwa [uIcc_of_le hT] at this
    have houter : ∫ s in t..T, ∫ ξ in (0 : ℝ)..s, M n ξ ≤ C * q ^ n * (T ^ 2 / 2) := by
      calc ∫ s in t..T, ∫ ξ in (0 : ℝ)..s, M n ξ ≤ ∫ s in t..T, C * q ^ n * s :=
            intervalIntegral.integral_mono_on ht.2
              ((hprim.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2)
              ((continuous_const.mul continuous_id).intervalIntegrable _ _)
              fun s hs => hinner s ⟨ht.1.trans hs.1, hs.2⟩
        _ = C * q ^ n * ((T ^ 2 - t ^ 2) / 2) := by
            rw [intervalIntegral.integral_const_mul, integral_id]
        _ ≤ C * q ^ n * (T ^ 2 / 2) := by
            have : 0 ≤ C * q ^ n := by positivity
            nlinarith [sq_nonneg t]
    calc M (n + 1) t ≤ K * ∫ s in t..T, ∫ ξ in (0 : ℝ)..s, M n ξ := hstep n t ht
      _ ≤ K * (C * q ^ n * (T ^ 2 / 2)) := mul_le_mul_of_nonneg_left houter hK
      _ = C * q ^ (n + 1) := by simp only [q, pow_succ]; ring

/-- **Iterates vanish on a short horizon.** Under the hypotheses of the iterated double-integral
estimate, if moreover every `M_n` is nonnegative on `[0, T]` and `K T² < 2`, then
`M_n(t) → 0` as `n → ∞` for every `t ∈ [0, T]`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Lemma 2.1 and its proof. -/
theorem tendsto_zero_of_double_integral {M : ℕ → ℝ → ℝ} {K T C : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hcont : ∀ n, ContinuousOn (M n) (Icc 0 T)) (h0 : ∀ t ∈ Icc 0 T, M 0 t ≤ C)
    (hstep : ∀ n, ∀ t ∈ Icc 0 T,
      M (n + 1) t ≤ K * ∫ s in t..T, ∫ ξ in (0 : ℝ)..s, M n ξ)
    (hnonneg : ∀ n, ∀ t ∈ Icc 0 T, 0 ≤ M n t) (hsmall : K * T ^ 2 < 2) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Tendsto (fun n => M n t) atTop (𝓝 0) := by
  have hbound := iterate_le_of_double_integral hK hT hC hcont h0 hstep
  have hq : Tendsto (fun n => C * (K * T ^ 2 / 2) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)).const_mul C
  exact squeeze_zero (fun n => hnonneg n t ht) (fun n => hbound n t ht) hq

/-- **Unique fixed point of the optimality map.** Let `X` be a nonempty complete metric space of
controls, `Z : X → Y` an adjoint map that is `L`-Lipschitz with `L < 1`, and `proj : Y → X` a
1-Lipschitz map (the pointwise clipping of the projection formulas). Then the optimality map
`u ↦ proj (Z u)` has exactly one fixed point: a control satisfying the projection formulas is
unique, and it exists.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, proof of Theorem 4.5 in the Appendix (the map `𝓗`). -/
theorem existsUnique_fixedPoint_of_lipschitz {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [MetricSpace Y] {Z : X → Y} {proj : Y → X} {L : NNReal} (hZ : LipschitzWith L Z)
    (hproj : LipschitzWith 1 proj) (hL : L < 1) : ∃! u, proj (Z u) = u := by
  have hc : ContractingWith L (proj ∘ Z) := ⟨hL, by simpa using hproj.comp hZ⟩
  refine ⟨ContractingWith.fixedPoint _ hc, ContractingWith.fixedPoint_isFixedPt hc, ?_⟩
  intro u hu
  exact ContractingWith.fixedPoint_unique hc hu

/-! ## Pathwise optimality and the expected cost -/

/-- **A pathwise optimal control minimizes the expected cost.** Let `J ω v` be the cost along the
sample path `ω` of a control `v`, `A ω` the admissible controls along `ω`, `u*` a control that is
almost surely optimal along each path (`J ω (u* ω) ≤ J ω v` for all `v ∈ A ω`), and `u` a control
that is almost surely admissible. If both costs are integrable, then
`E[J(u*)] ≤ E[J(u)]`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Remark 4.3. -/
theorem integral_le_of_ae_pathwise_optimal {Ω U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Ω → U → ℝ} {A : Ω → Set U} {ustar u : Ω → U}
    (hopt : ∀ᵐ ω ∂P, ∀ v ∈ A ω, J ω (ustar ω) ≤ J ω v) (hu : ∀ᵐ ω ∂P, u ω ∈ A ω)
    (h₁ : Integrable (fun ω => J ω (ustar ω)) P) (h₂ : Integrable (fun ω => J ω (u ω)) P) :
    ∫ ω, J ω (ustar ω) ∂P ≤ ∫ ω, J ω (u ω) ∂P :=
  integral_mono_ae h₁ h₂ (by filter_upwards [hopt, hu] with ω h h' using h _ h')

/-! ## Data of the controlled stochastic system -/

/-- **The controlled stochastic tumour model.** The rates of the spheroid model together with the
diffusion coefficients `D₁ > 0` of the nutrient and `D₂ > 0` of the drug, the noise coefficients
`h¹ᵢ(ρ), …, h⁵ᵢ(ρ)` (`i = 0, …, m`) of the nutrient, drug, proliferating, quiescent and dead
equations, and the constants `rᵢ` of the radius noise `B_* = ∑ᵢ rᵢ Bᵢ`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (31)–(41). -/
structure TumourModel (m : ℕ) extends Rates where
  /-- Diffusion coefficient `D₁` of the nutrient. -/
  D₁ : ℝ
  /-- Diffusion coefficient `D₂` of the drug. -/
  D₂ : ℝ
  /-- The nutrient diffuses. -/
  D₁_pos : 0 < D₁
  /-- The drug diffuses. -/
  D₂_pos : 0 < D₂
  /-- Noise coefficients `h¹ᵢ(ρ)` of the nutrient equation. -/
  noiseC : Fin (m + 1) → ℝ → ℝ
  /-- Noise coefficients `h²ᵢ(ρ)` of the drug equation. -/
  noiseW : Fin (m + 1) → ℝ → ℝ
  /-- Noise coefficients `h³ᵢ(ρ)` of the proliferating-cell equation. -/
  noiseP : Fin (m + 1) → ℝ → ℝ
  /-- Noise coefficients `h⁴ᵢ(ρ)` of the quiescent-cell equation. -/
  noiseQ : Fin (m + 1) → ℝ → ℝ
  /-- Noise coefficients `h⁵ᵢ(ρ)` of the dead-cell equation. -/
  noiseA : Fin (m + 1) → ℝ → ℝ
  /-- Constants `rᵢ` of the radius noise `B_* = ∑ᵢ rᵢ Bᵢ`. -/
  noiseR : Fin (m + 1) → ℝ

/-- **Initial and boundary data of the tumour model.** Initial profiles `c₀(ρ)`, `w₀(ρ)`, `p₀(ρ)`,
`q₀(ρ)`, `a₀(ρ)` on `[0, 1]`, the given boundary values `c₁(τ)`, `w₁(τ)` of the nutrient and drug
on the sphere `ρ = 1`, and the initial radius `η₀`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (30)–(41). -/
structure InitialData where
  /-- Initial nutrient profile `c₀(ρ)`. -/
  c₀ : ℝ → ℝ
  /-- Initial drug profile `w₀(ρ)`. -/
  w₀ : ℝ → ℝ
  /-- Initial proliferating density `p₀(ρ)`. -/
  p₀ : ℝ → ℝ
  /-- Initial quiescent density `q₀(ρ)`. -/
  q₀ : ℝ → ℝ
  /-- Initial dead density `a₀(ρ)`. -/
  a₀ : ℝ → ℝ
  /-- Given boundary nutrient value `c₁(τ)`. -/
  c₁ : ℝ → ℝ
  /-- Given boundary drug value `w₁(τ)`. -/
  w₁ : ℝ → ℝ
  /-- Initial radius `η₀`. -/
  η₀ : ℝ

/-- **Controls of the tumour model.** Interior nutrient and drug sources `u₁(ρ, τ)`, `u₂(ρ, τ)`
added to the drifts of the nutrient and drug equations, and boundary supplies `c̄(τ)`, `w̄(τ)`
added to the boundary values `c₁`, `w₁`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equations (57)–(67). -/
structure Control where
  /-- Interior nutrient source `u₁(ρ, τ)`. -/
  u₁ : ℝ → ℝ → ℝ
  /-- Interior drug source `u₂(ρ, τ)`. -/
  u₂ : ℝ → ℝ → ℝ
  /-- Boundary nutrient supply `c̄(τ)`. -/
  cb : ℝ → ℝ
  /-- Boundary drug supply `w̄(τ)`. -/
  wb : ℝ → ℝ

/-- **Bounds of the admissible controls.** Lower and upper bounds `l₁*`, `l₁**`, `l₂*`, `l₂**` of
the interior sources on `[0, 1] × [0, T]` and `l₃*`, `l₃**`, `l₄*`, `l₄**` of the boundary supplies
on `[0, T]`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equations (53)–(56). -/
structure ControlBounds where
  /-- Lower bound `l₁*` of the nutrient source. -/
  l₁ : ℝ → ℝ → ℝ
  /-- Upper bound `l₁**` of the nutrient source. -/
  L₁ : ℝ → ℝ → ℝ
  /-- Lower bound `l₂*` of the drug source. -/
  l₂ : ℝ → ℝ → ℝ
  /-- Upper bound `l₂**` of the drug source. -/
  L₂ : ℝ → ℝ → ℝ
  /-- Lower bound `l₃*` of the boundary nutrient supply. -/
  l₃ : ℝ → ℝ
  /-- Upper bound `l₃**` of the boundary nutrient supply. -/
  L₃ : ℝ → ℝ
  /-- Lower bound `l₄*` of the boundary drug supply. -/
  l₄ : ℝ → ℝ
  /-- Upper bound `l₄**` of the boundary drug supply. -/
  L₄ : ℝ → ℝ

/-- **Admissible controls.** A control `(u₁, u₂, c̄, w̄)` lies in `𝒞_ad × 𝒲_ad × 𝒞¹_ad × 𝒲¹_ad`
on the horizon `T` with exponent `p` and the bounds `Bd`: `u₁`, `u₂` are continuous on
`[0, 1] × [0, T]` between `l₁*, l₁**` and `l₂*, l₂**`, and `c̄`, `w̄` are continuous on `[0, T]`
with derivative in `Lᵖ`, vanish at `0`, and lie between `l₃*, l₃**` and `l₄*, l₄**`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equations (53)–(56). -/
def Control.Admissible (T p : ℝ) (Bd : ControlBounds) (u : Control) : Prop :=
  u.u₁ ∈ interiorAdmissible T Bd.l₁ Bd.L₁ ∧ u.u₂ ∈ interiorAdmissible T Bd.l₂ Bd.L₂ ∧
    u.cb ∈ boundaryAdmissible T p Bd.l₃ Bd.L₃ ∧ u.wb ∈ boundaryAdmissible T p Bd.l₄ Bd.L₄

/-- **Controls agreeing on their domains.** Two controls agree on `[0, 1] × [0, T]` (interior
sources) and on `[0, T]` (boundary supplies); values elsewhere are irrelevant.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equations (53)–(56). -/
def Control.EqOnDomain (T : ℝ) (u u' : Control) : Prop :=
  EqOn (Function.uncurry u.u₁) (Function.uncurry u'.u₁) (rectangle T) ∧
    EqOn (Function.uncurry u.u₂) (Function.uncurry u'.u₂) (rectangle T) ∧
    EqOn u.cb u'.cb (Icc 0 T) ∧ EqOn u.wb u'.wb (Icc 0 T)

/-- **State of the tumour model on the fixed ball.** Nutrient and drug concentrations `c(ρ, τ)`,
`w(ρ, τ)`, densities `p(ρ, τ)`, `q(ρ, τ)`, `a(ρ, τ)` of proliferating, quiescent and dead cells,
and the radius `η(τ)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (28)–(29) and (31)–(41). -/
structure State where
  /-- Nutrient concentration `c(ρ, τ)`. -/
  c : ℝ → ℝ → ℝ
  /-- Drug concentration `w(ρ, τ)`. -/
  w : ℝ → ℝ → ℝ
  /-- Proliferating density `p(ρ, τ)`. -/
  p : ℝ → ℝ → ℝ
  /-- Quiescent density `q(ρ, τ)`. -/
  q : ℝ → ℝ → ℝ
  /-- Dead density `a(ρ, τ)`. -/
  a : ℝ → ℝ → ℝ
  /-- Tumour radius `η(τ)`. -/
  η : ℝ → ℝ

/-- **States agreeing on their domains.** Two states agree on `[0, 1] × [0, T]` in every density
and concentration and on `[0, T]` in the radius.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 3.1. -/
def State.EqOnDomain (T : ℝ) (S S' : State) : Prop :=
  EqOn (Function.uncurry S.c) (Function.uncurry S'.c) (rectangle T) ∧
    EqOn (Function.uncurry S.w) (Function.uncurry S'.w) (rectangle T) ∧
    EqOn (Function.uncurry S.p) (Function.uncurry S'.p) (rectangle T) ∧
    EqOn (Function.uncurry S.q) (Function.uncurry S'.q) (rectangle T) ∧
    EqOn (Function.uncurry S.a) (Function.uncurry S'.a) (rectangle T) ∧
    EqOn S.η S'.η (Icc 0 T)

/-- **Adjoint state of the tumour control problem.** Adjoint variables `z_c(ρ, τ)`, `z_w(ρ, τ)`,
`z_p(ρ, τ)`, `z_q(ρ, τ)`, `z_a(ρ, τ)` of the concentrations and densities and `z_η(τ)` of the
radius.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, equations (70)–(82). -/
structure Adjoint where
  /-- Adjoint `z_c(ρ, τ)` of the nutrient concentration. -/
  zc : ℝ → ℝ → ℝ
  /-- Adjoint `z_w(ρ, τ)` of the drug concentration. -/
  zw : ℝ → ℝ → ℝ
  /-- Adjoint `z_p(ρ, τ)` of the proliferating density. -/
  zp : ℝ → ℝ → ℝ
  /-- Adjoint `z_q(ρ, τ)` of the quiescent density. -/
  zq : ℝ → ℝ → ℝ
  /-- Adjoint `z_a(ρ, τ)` of the dead density. -/
  za : ℝ → ℝ → ℝ
  /-- Adjoint `z_η(τ)` of the radius. -/
  zη : ℝ → ℝ

/-- **Adjoint states agreeing on their domains.** Two adjoint states agree on `[0, 1] × [0, T]`
in every field and on `[0, T]` in the radius adjoint.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.2. -/
def Adjoint.EqOnDomain (T : ℝ) (Z Z' : Adjoint) : Prop :=
  EqOn (Function.uncurry Z.zc) (Function.uncurry Z'.zc) (rectangle T) ∧
    EqOn (Function.uncurry Z.zw) (Function.uncurry Z'.zw) (rectangle T) ∧
    EqOn (Function.uncurry Z.zp) (Function.uncurry Z'.zp) (rectangle T) ∧
    EqOn (Function.uncurry Z.zq) (Function.uncurry Z'.zq) (rectangle T) ∧
    EqOn (Function.uncurry Z.za) (Function.uncurry Z'.za) (rectangle T) ∧
    EqOn Z.zη Z'.zη (Icc 0 T)

/-! ## Function spaces of the hypotheses and of the solutions -/

/-- **Parabolic Hölder condition `C^{α, α/2}`.** A function `f` on a set `S ⊆ E × ℝ` of
space-time points `(x, t)` satisfies `‖f(x, t) - f(y, s)‖ ≤ L (‖x - y‖² + |t - s|)^{α/2}` on `S`
for some constant `L`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Definition 2.1. -/
def HolderParabolic {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (α : ℝ)
    (S : Set (E × ℝ)) (f : E × ℝ → F) : Prop :=
  ∃ L : ℝ, ∀ z ∈ S, ∀ z' ∈ S, ‖f z - f z'‖ ≤ L * (‖z.1 - z'.1‖ ^ 2 + |z.2 - z'.2|) ^ (α / 2)

/-- **Parabolic Hölder space `C^{2+α, 1+α/2}`.** A function `f(x, t)` on `E × ℝ` is twice
continuously differentiable in `x` and differentiable in `t`, and `f`, its spatial derivatives
`D_x f`, `D_x² f` and its time derivative `∂_t f` satisfy the parabolic Hölder condition of
exponent `α` on `S`. Derivatives are taken of `f` on the whole space, which by extension is no
restriction for a closed cylinder `S`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Definition 2.1 with `k = 1`. -/
def HolderParabolicTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ)
    (S : Set (E × ℝ)) (f : E × ℝ → ℝ) : Prop :=
  (∀ t, ContDiff ℝ 2 fun x => f (x, t)) ∧ (∀ x, Differentiable ℝ fun t => f (x, t)) ∧
    HolderParabolic α S f ∧ HolderParabolic α S (fun z => fderiv ℝ (fun x => f (x, z.2)) z.1) ∧
    HolderParabolic α S (fun z => fderiv ℝ (fderiv ℝ fun x => f (x, z.2)) z.1) ∧
    HolderParabolic α S (fun z => deriv (fun t => f (z.1, t)) z.2)

/-- **Hölder space `C^{1+β}[0, T]`.** A function `f : ℝ → ℝ` is differentiable and its derivative
satisfies `|f'(s) - f'(t)| ≤ L |s - t|^β` on `[0, T]` for some `L`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, regularity of `r₃*`, `r₄*`, `l₃*`, `l₃**`, `l₄*`, `l₄**`
(with `β = α / 2`). -/
def HolderOne (β T : ℝ) (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧
    ∃ L : ℝ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |deriv f s - deriv f t| ≤ L * |s - t| ^ β

/-- **Radial derivative on the closed unit interval.** `∂_ρ Y(ρ, τ)`, the derivative of
`ρ ↦ Y(ρ, τ)` within `[0, 1]` (one-sided at `ρ = 0` and `ρ = 1`).

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (31)–(41). -/
def radialDeriv (Y : ℝ → ℝ → ℝ) (ρ τ : ℝ) : ℝ := derivWithin (fun s => Y s τ) (Icc 0 1) ρ

/-- **Radial Laplacian.** `ρ⁻² ∂_ρ(ρ² ∂_ρ Y) = ∂_ρ² Y + (2 / ρ) ∂_ρ Y`, the Laplacian of the radial
function `x ↦ Y(|x|, τ)` on the unit ball of `ℝ³` at `ρ = |x| > 0`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (31) and (57). -/
def radialLaplacian (Y : ℝ → ℝ → ℝ) (ρ τ : ℝ) : ℝ :=
  radialDeriv (radialDeriv Y) ρ τ + 2 / ρ * radialDeriv Y ρ τ

/-- **Radial anisotropic Sobolev space `W^{2,1}_p` on the unit ball.** A function `Y(ρ, τ)` such
that `(x, τ) ↦ Y(|x|, τ)` lies in `W^{2,1}_p(Q¹_T)`, `Q¹_T = {|x| < 1} × (0, T]`, written in polar
coordinates (volume element `ρ² dρ dτ` up to `4π`): `Y` and `∂_ρ Y` are continuous on
`[0, 1] × [0, T]` (which `p > 5` guarantees by the anisotropic embedding theorem), `∂_ρ Y` is
absolutely continuous in `ρ` for almost every `τ` and `Y` absolutely continuous in `τ` for almost
every `ρ` (the absolutely continuous representative on lines), and the second spatial derivatives
`∂_ρ² Y`, `ρ⁻¹ ∂_ρ Y` and the time derivative `∂_τ Y` lie in `Lᵖ(ρ² dρ dτ)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Definition 2.2, Lemma 2.2 and Remark 3.1. -/
def RadialSobolev (p T : ℝ) (Y : ℝ → ℝ → ℝ) : Prop :=
  let μ : Measure (ℝ × ℝ) :=
    (volume.restrict (rectangle T)).withDensity fun z => ENNReal.ofReal (z.1 ^ 2)
  ContinuousOn (Function.uncurry Y) (rectangle T) ∧
    (∀ τ ∈ Icc 0 T, ∀ ρ ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (fun s => Y s τ) (Icc 0 1) ρ) ∧
    ContinuousOn (Function.uncurry (radialDeriv Y)) (rectangle T) ∧
    (∀ᵐ τ ∂(volume.restrict (Icc 0 T)), AbsolutelyContinuousOnInterval (radialDeriv Y · τ) 0 1) ∧
    (∀ᵐ ρ ∂(volume.restrict (Icc (0 : ℝ) 1)), AbsolutelyContinuousOnInterval (Y ρ) 0 T) ∧
    MemLp (fun z => radialDeriv (radialDeriv Y) z.1 z.2) (ENNReal.ofReal p) μ ∧
    MemLp (fun z => z.1⁻¹ * radialDeriv Y z.1 z.2) (ENNReal.ofReal p) μ ∧
    MemLp (fun z => deriv (Y z.1) z.2) (ENNReal.ofReal p) μ

/-- **Pathwise strong solution of a radial parabolic equation with multiplicative noise.** Along a
sample path, `Y` solves `dY = (D ρ⁻² ∂_ρ(ρ² ∂_ρ Y) + F) dτ + Y ∑ᵢ kᵢ dBᵢ` on `[0, T]`, with
`∂_ρ Y(0, τ) = 0`, `Y(1, τ) = y_b(τ)` and `Y(ρ, τ₀) = y₀(ρ)` (`τ₀ = 0` for an initial value,
`τ₀ = T` for a terminal value), in the sense used by the source: `Y = e^{X} 𝔜` with
`X = ∑ᵢ kᵢ Bᵢ`, where `𝔜 = e^{-X} Y` lies in the radial `W^{2,1}_p` space and, almost everywhere
on `[0, 1] × [0, T]`, `∂_τ 𝔜 = e^{-X} (D ρ⁻² ∂_ρ(ρ² ∂_ρ Y) + F) - κ 𝔜` with the Itô correction
`κ = (1/2) ∑ᵢ kᵢ²` (Itô's product rule turns the stochastic equation into this one).

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Lemma 3.1 and its proof in the Appendix. -/
def IsPathwiseParabolic (p T D : ℝ) (X : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (Y F : ℝ → ℝ → ℝ) (τ₀ : ℝ)
    (y₀ yb : ℝ → ℝ) : Prop :=
  RadialSobolev p T (fun ρ τ => Real.exp (-X ρ τ) * Y ρ τ) ∧
    (∀ ρ ∈ Icc (0 : ℝ) 1, Y ρ τ₀ = y₀ ρ) ∧
    (∀ τ ∈ Icc 0 T, Y 1 τ = yb τ ∧ radialDeriv Y 0 τ = 0) ∧
    ∀ᵐ z ∂(volume.restrict (rectangle T)),
      HasDerivAt (fun τ => Real.exp (-X z.1 τ) * Y z.1 τ)
        (Real.exp (-X z.1 z.2) * (D * radialLaplacian Y z.1 z.2 + F z.1 z.2) -
          κ z.1 * (Real.exp (-X z.1 z.2) * Y z.1 z.2)) z.2

/-- **Pathwise classical solution of a transport equation with multiplicative noise.** Along a
sample path, `Y` solves `dY = F dτ + Y ∑ᵢ kᵢ dBᵢ` on `[0, 1] × [0, T]` with `Y(ρ, τ₀) = y₀(ρ)`
(`F` contains the transport term `-v ∂_ρ Y`): `Y` and `∂_ρ Y` are continuous on the rectangle and,
for every `ρ ∈ [0, 1]` and `τ ∈ [0, T]`, with `X = ∑ᵢ kᵢ Bᵢ` and the Itô correction `κ`,
`e^{-X(ρ,τ)} Y(ρ, τ) = e^{-X(ρ,τ₀)} y₀(ρ) + ∫_{τ₀}^{τ} (e^{-X} F - κ e^{-X} Y)(ρ, s) ds`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Lemma 3.2 and its proof in the Appendix. -/
def IsPathwiseTransport (T : ℝ) (X : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (Y F : ℝ → ℝ → ℝ) (τ₀ : ℝ)
    (y₀ : ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry Y) (rectangle T) ∧
    (∀ τ ∈ Icc 0 T, ∀ ρ ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (fun s => Y s τ) (Icc 0 1) ρ) ∧
    ContinuousOn (Function.uncurry (radialDeriv Y)) (rectangle T) ∧
    ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc 0 T,
      Real.exp (-X ρ τ) * Y ρ τ = Real.exp (-X ρ τ₀) * y₀ ρ +
        ∫ s in τ₀..τ, (Real.exp (-X ρ s) * F ρ s - κ ρ * (Real.exp (-X ρ s) * Y ρ s))

/-- **Pathwise solution of a scalar linear equation with multiplicative noise.** Along a sample
path, `y` solves `dy = f dτ + y dB_*` on `[0, T]` with `y(τ₀) = y₀`, with `B_* = ∑ᵢ rᵢ Bᵢ` and the
Itô correction `κ = (1/2) ∑ᵢ rᵢ²`: `y` is continuous on `[0, T]` and
`e^{-B_*(τ)} y(τ) = e^{-B_*(τ₀)} y₀ + ∫_{τ₀}^{τ} (e^{-B_*} f - κ e^{-B_*} y)(s) ds` for
`τ ∈ [0, T]`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, equation (67) and Theorem 3.1. -/
def IsPathwiseScalar (T : ℝ) (Bstar : ℝ → ℝ) (κ : ℝ) (y f : ℝ → ℝ) (τ₀ y₀ : ℝ) : Prop :=
  ContinuousOn y (Icc 0 T) ∧
    ∀ τ ∈ Icc 0 T, Real.exp (-Bstar τ) * y τ = Real.exp (-Bstar τ₀) * y₀ +
      ∫ s in τ₀..τ, (Real.exp (-Bstar s) * f s - κ * (Real.exp (-Bstar s) * y s))

/-! ## The controlled state system -/

namespace TumourModel

variable {m : ℕ} (M : TumourModel m)

/-- **Volume source of a state.** `h(ρ, τ) = (K_B(c) p - K_R a) / N` evaluated along the state `S`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equation (67). -/
def source (S : State) (ρ τ : ℝ) : ℝ := M.volumeSource (S.c ρ τ) (S.p ρ τ) (S.a ρ τ)

/-- **Radial velocity of a state.** `u(ρ, τ) = η(τ)² ρ⁻² ∫₀^ρ s² h(s, τ) ds`, the solution of
`ρ⁻² ∂_ρ(ρ² u) = η² h`, `u(0, τ) = 0`, for the volume source `h` of the state `S`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equation (67). -/
def velocity (S : State) (ρ τ : ℝ) : ℝ := radialVelocity (S.η τ) (fun s => M.source S s τ) ρ

/-- **Transport velocity of a state.** `v(ρ, τ) = u(ρ, τ) - ρ u(1, τ)` for the radial velocity `u`
of the state `S`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equation (67). -/
def cellVelocity (S : State) (ρ τ : ℝ) : ℝ := transportVelocity (fun s => M.velocity S s τ) ρ

/-- **Radius noise path.** `B_*(τ) = ∑ᵢ rᵢ Bᵢ(τ)` along the sample path `B`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, equation (67). -/
def radiusNoise (B : ℝ → Fin (m + 1) → ℝ) (τ : ℝ) : ℝ := ∑ i, M.noiseR i * B τ i

/-- **Itô correction of the radius noise.** `(1/2) ∑ᵢ rᵢ²`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, equations (67) and (82). -/
def radiusCorrection : ℝ := (∑ i, M.noiseR i ^ 2) / 2

/-- **Pathwise solution of the controlled stochastic tumour system.** Along the sample path `B`,
on the horizon `T` with Sobolev exponent `p`, the state `S = (c, w, p, q, a, η)` solves, with the
control `u = (u₁, u₂, c̄, w̄)`, the radial velocity `u(ρ, τ)` and the transport velocity `v(ρ, τ)`
of `S`:
`dc = (D₁ ρ⁻² ∂_ρ(ρ² ∂_ρ c) + u(1, τ) ρ ∂_ρ c - η² f(c, p, q) + u₁) dτ + c ∑ᵢ h¹ᵢ dBᵢ`,
`∂_ρ c(0, τ) = 0`, `c(1, τ) = c₁(τ) + c̄(τ)`, `c(ρ, 0) = c₀(ρ)`;
`dw = (D₂ ρ⁻² ∂_ρ(ρ² ∂_ρ w) + u(1, τ) ρ ∂_ρ w - η² g(w, p, q) + u₂) dτ + w ∑ᵢ h²ᵢ dBᵢ`,
`∂_ρ w(0, τ) = 0`, `w(1, τ) = w₁(τ) + w̄(τ)`, `w(ρ, 0) = w₀(ρ)`;
`dp + v ∂_ρ p dτ = G₁ dτ + p ∑ᵢ h³ᵢ dBᵢ`, and likewise `q` with `G₂, h⁴` and `a` with `G₃, h⁵`,
from `p₀, q₀, a₀`; and `dη = η u(1, τ) dτ + η dB_*`, `η(0) = η₀`. The nutrient and drug equations
are solved in the pathwise strong sense (`IsPathwiseParabolic`), the transport equations in the
pathwise classical sense (`IsPathwiseTransport`) and the radius equation pathwise
(`IsPathwiseScalar`).

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equations (57)–(67), with Lemmas 3.1 and 3.2. -/
def IsPathwiseState (I : InitialData) (B : ℝ → Fin (m + 1) → ℝ) (p T : ℝ) (u : Control)
    (S : State) : Prop :=
  IsPathwiseParabolic p T M.D₁ (noiseExponent M.noiseC B) (itoCorrection M.noiseC) S.c
      (fun ρ τ => M.velocity S 1 τ * ρ * radialDeriv S.c ρ τ -
        S.η τ ^ 2 * M.nutrientUptake (S.c ρ τ) (S.p ρ τ) (S.q ρ τ) + u.u₁ ρ τ)
      0 I.c₀ (fun τ => I.c₁ τ + u.cb τ) ∧
    IsPathwiseParabolic p T M.D₂ (noiseExponent M.noiseW B) (itoCorrection M.noiseW) S.w
      (fun ρ τ => M.velocity S 1 τ * ρ * radialDeriv S.w ρ τ -
        S.η τ ^ 2 * M.drugUptake (S.w ρ τ) (S.p ρ τ) (S.q ρ τ) + u.u₂ ρ τ)
      0 I.w₀ (fun τ => I.w₁ τ + u.wb τ) ∧
    IsPathwiseTransport T (noiseExponent M.noiseP B) (itoCorrection M.noiseP) S.p
      (fun ρ τ => -(M.cellVelocity S ρ τ * radialDeriv S.p ρ τ) +
        M.proliferatingGrowth (S.η τ) (S.c ρ τ) (S.w ρ τ) (S.p ρ τ) (S.q ρ τ) (S.a ρ τ))
      0 I.p₀ ∧
    IsPathwiseTransport T (noiseExponent M.noiseQ B) (itoCorrection M.noiseQ) S.q
      (fun ρ τ => -(M.cellVelocity S ρ τ * radialDeriv S.q ρ τ) +
        M.quiescentGrowth (S.η τ) (S.c ρ τ) (S.w ρ τ) (S.p ρ τ) (S.q ρ τ) (S.a ρ τ))
      0 I.q₀ ∧
    IsPathwiseTransport T (noiseExponent M.noiseA B) (itoCorrection M.noiseA) S.a
      (fun ρ τ => -(M.cellVelocity S ρ τ * radialDeriv S.a ρ τ) +
        M.deadGrowth (S.η τ) (S.c ρ τ) (S.w ρ τ) (S.p ρ τ) (S.q ρ τ) (S.a ρ τ))
      0 I.a₀ ∧
    IsPathwiseScalar T (M.radiusNoise B) M.radiusCorrection S.η
      (fun τ => S.η τ * M.velocity S 1 τ) 0 I.η₀

/-! ## The adjoint system -/

/-- **Arguments of the reaction terms along a state.** The vector
`(η(τ), c(ρ, τ), w(ρ, τ), p(ρ, τ), q(ρ, τ), a(ρ, τ))`, indexed `0, …, 5`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, the points `X*` and `Y*` after equation (72). -/
def argsAt (S : State) (ρ τ : ℝ) : Fin 6 → ℝ :=
  ![S.η τ, S.c ρ τ, S.w ρ τ, S.p ρ τ, S.q ρ τ, S.a ρ τ]

/-- **Partial derivative of a reaction term.** `∂F/∂xⱼ (x)`, the derivative of
`t ↦ F(x₀, …, t, …, x₅)` (argument `j` replaced by `t`) at `t = xⱼ`; the arguments are indexed
`η = 0`, `c = 1`, `w = 2`, `p = 3`, `q = 4`, `a = 5`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, equations (70)–(82). -/
def partialAt (F : (Fin 6 → ℝ) → ℝ) (x : Fin 6 → ℝ) (j : Fin 6) : ℝ :=
  deriv (fun t => F (Function.update x j t)) (x j)

/-- **Nutrient reaction term `f₁ = η² f(c, p, q)`** as a function of
`(η, c, w, p, q, a)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, after equation (72). -/
def nutrientTerm (x : Fin 6 → ℝ) : ℝ := x 0 ^ 2 * M.nutrientUptake (x 1) (x 3) (x 4)

/-- **Drug reaction term `g₁ = η² g(w, p, q)`** as a function of `(η, c, w, p, q, a)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, after equation (75). -/
def drugTerm (x : Fin 6 → ℝ) : ℝ := x 0 ^ 2 * M.drugUptake (x 2) (x 3) (x 4)

/-- **Proliferating growth term `G₁`** as a function of `(η, c, w, p, q, a)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, equations (63)–(65). -/
def growthP (x : Fin 6 → ℝ) : ℝ := M.proliferatingGrowth (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- **Quiescent growth term `G₂`** as a function of `(η, c, w, p, q, a)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, equations (63)–(65). -/
def growthQ (x : Fin 6 → ℝ) : ℝ := M.quiescentGrowth (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- **Dead-cell growth term `G₃`** as a function of `(η, c, w, p, q, a)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, equations (63)–(65). -/
def growthA (x : Fin 6 → ℝ) : ℝ := M.deadGrowth (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- **Radius-source term `η³ h`** as a function of `(η, c, w, p, q, a)`, with the volume source
`h = (K_B(c) p - K_R a) / N`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, after equation (72). -/
def sourceCube (x : Fin 6 → ℝ) : ℝ := x 0 ^ 3 * M.volumeSource (x 1) (x 3) (x 5)

/-- **Velocity-source term `η² h`** as a function of `(η, c, w, p, q, a)`, with the volume source
`h = (K_B(c) p - K_R a) / N`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, after equation (72). -/
def sourceSq (x : Fin 6 → ℝ) : ℝ := x 0 ^ 2 * M.volumeSource (x 1) (x 3) (x 5)

/-- **Boundary-velocity coupling `F₁*`.** `F₁*(τ) = ∫₀¹ ρ³ (∂_ρ c* z_c + ∂_ρ w* z_w) dρ` for the
state `S` and the adjoint `Z`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, after equation (72). -/
def couplingF (S : State) (Z : Adjoint) (τ : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..1, ρ ^ 3 * (radialDeriv S.c ρ τ * Z.zc ρ τ + radialDeriv S.w ρ τ * Z.zw ρ τ)

/-- **Density-gradient pairing `φ`.** `φ(ρ, τ) = ∂_ρ p* z_p + ∂_ρ q* z_q + ∂_ρ a* z_a` for the
state `S` and the adjoint `Z`, the integrand of the transport-velocity coupling `A₁*`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, after equation (72). -/
def densityPairing (S : State) (Z : Adjoint) (ρ τ : ℝ) : ℝ :=
  radialDeriv S.p ρ τ * Z.zp ρ τ + radialDeriv S.q ρ τ * Z.zq ρ τ + radialDeriv S.a ρ τ * Z.za ρ τ

/-- **Transport-velocity coupling `A₁*`.** With the density-gradient pairing
`φ = ∂_ρ p* z_p + ∂_ρ q* z_q + ∂_ρ a* z_a`,
`A₁*(ρ, τ) = ∫₀^ρ φ(s, τ) ds - ∫₀¹ (1 - s³) φ(s, τ) ds` for the state `S` and the adjoint `Z`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, after equation (72). -/
def couplingA (S : State) (Z : Adjoint) (ρ τ : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..ρ, densityPairing S Z s τ) -
    ∫ s in (0 : ℝ)..1, (1 - s ^ 3) * densityPairing S Z s τ

/-- **Adjoint coupling in the variable `j`.** At `(ρ, τ)`, with all partial derivatives at the
state point `(η*, c*, w*, p*, q*, a*)`:
`-∂ⱼf₁ z_c - ∂ⱼg₁ z_w + ∂ⱼG₁ z_p + ∂ⱼG₂ z_q + ∂ⱼG₃ z_a + ∂ⱼ(η*³ h) z_η + ∂ⱼ(η*² h) (F₁* + A₁*)`.
For `j = c` this is `f*`, for `j = w` it is `g*`, and for `j = p, q, a` it is the bracket of the
corresponding adjoint transport equation without the cost term.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, equations (70)–(81). -/
def coupling (S : State) (Z : Adjoint) (j : Fin 6) (ρ τ : ℝ) : ℝ :=
  -(partialAt M.nutrientTerm (argsAt S ρ τ) j * Z.zc ρ τ) -
    partialAt M.drugTerm (argsAt S ρ τ) j * Z.zw ρ τ +
    partialAt M.growthP (argsAt S ρ τ) j * Z.zp ρ τ +
    partialAt M.growthQ (argsAt S ρ τ) j * Z.zq ρ τ +
    partialAt M.growthA (argsAt S ρ τ) j * Z.za ρ τ +
    partialAt M.sourceCube (argsAt S ρ τ) j * Z.zη τ +
    partialAt M.sourceSq (argsAt S ρ τ) j * (couplingF S Z τ + couplingA S Z ρ τ)

/-- **Radius-adjoint forcing `h*`.** For the state `S` with radial velocity `u*` and the adjoint
`Z`,
`h* = u*(1, τ) z_η + η*² (∫₀¹ 2ρ² h dρ) z_η + η* ∫₀¹ 2ρ² h (F₁* + A₁*) dρ
  + ∫₀¹ ρ² (-∂_η f₁ z_c - ∂_η g₁ z_w + ∂_η G₁ z_p + ∂_η G₂ z_q + ∂_η G₃ z_a) dρ`,
with `h` the volume source of `S` and partial derivatives at the state point.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, equation (82) and the formula for `h*` after it. -/
def radiusForcing (S : State) (Z : Adjoint) (τ : ℝ) : ℝ :=
  M.velocity S 1 τ * Z.zη τ +
    S.η τ ^ 2 * (∫ ρ in (0 : ℝ)..1, 2 * ρ ^ 2 * M.source S ρ τ) * Z.zη τ +
    S.η τ * (∫ ρ in (0 : ℝ)..1,
      2 * ρ ^ 2 * M.source S ρ τ * (couplingF S Z τ + couplingA S Z ρ τ)) +
    ∫ ρ in (0 : ℝ)..1, ρ ^ 2 * (-(partialAt M.nutrientTerm (argsAt S ρ τ) 0 * Z.zc ρ τ) -
      partialAt M.drugTerm (argsAt S ρ τ) 0 * Z.zw ρ τ +
      partialAt M.growthP (argsAt S ρ τ) 0 * Z.zp ρ τ +
      partialAt M.growthQ (argsAt S ρ τ) 0 * Z.zq ρ τ +
      partialAt M.growthA (argsAt S ρ τ) 0 * Z.za ρ τ)

/-- **Divergence of the transport velocity.** `ρ⁻² ∂_ρ(ρ² v*) = η*² h - 3 u*(1, τ)` for
`v* = u* - ρ u*(1, τ)` with `ρ⁻² ∂_ρ(ρ² u*) = η*² h`, written in this closed form, which is also
its continuous value at `ρ = 0`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, equations (76)–(81), with equation (67). -/
def cellVelocityDiv (S : State) (ρ τ : ℝ) : ℝ := S.η τ ^ 2 * M.source S ρ τ - 3 * M.velocity S 1 τ

/-- **Pathwise solution of the stochastic adjoint system.** Along the sample path `B`, on the
horizon `T` with exponent `p`, for the state `S` (radial velocity `u*`, transport velocity `v*`)
and the cost data `W`, the adjoint `Z` solves the backward system with zero terminal data at `T`:
`dz_c = (-D₁ ρ⁻² ∂_ρ(ρ² ∂_ρ z_c) + u*(1, τ) ρ ∂_ρ z_c + 3 u*(1, τ) z_c + z_c ∑ᵢ (h¹ᵢ)² - f*) dτ
  - z_c ∑ᵢ h¹ᵢ dBᵢ`, `∂_ρ z_c(0, τ) = z_c(1, τ) = 0`, and likewise `z_w` with `D₂`, `h²` and `g*`;
`dz_p + v* ∂_ρ z_p dτ + ρ⁻² ∂_ρ(ρ² v*) z_p dτ = -z_p ∑ᵢ h³ᵢ dBᵢ + z_p ∑ᵢ (h³ᵢ)² dτ
  - (coupling in p + λ₁ p*) dτ`, likewise `z_q` with `h⁴` and `λ₂ q*`, and `z_a` with `h⁵` and no
cost term; and `dz_η = -z_η dB_* + z_η ∑ᵢ rᵢ² dτ - h* dτ`. The multiplicative noise
`-Y ∑ᵢ kᵢ dBᵢ` is read with the same Itô rule as in the state system (`Y = e^{-∑ᵢ kᵢ Bᵢ} 𝔜`).

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4.1, equations (70)–(82), and Theorem 4.2 with its proof. -/
def IsPathwiseAdjoint (W : CostData) (B : ℝ → Fin (m + 1) → ℝ) (p T : ℝ) (S : State)
    (Z : Adjoint) : Prop :=
  IsPathwiseParabolic p T (-M.D₁) (fun ρ τ => -noiseExponent M.noiseC B ρ τ)
      (itoCorrection M.noiseC) Z.zc
      (fun ρ τ => M.velocity S 1 τ * ρ * radialDeriv Z.zc ρ τ + 3 * M.velocity S 1 τ * Z.zc ρ τ +
        2 * itoCorrection M.noiseC ρ * Z.zc ρ τ - M.coupling S Z 1 ρ τ)
      T 0 0 ∧
    IsPathwiseParabolic p T (-M.D₂) (fun ρ τ => -noiseExponent M.noiseW B ρ τ)
      (itoCorrection M.noiseW) Z.zw
      (fun ρ τ => M.velocity S 1 τ * ρ * radialDeriv Z.zw ρ τ + 3 * M.velocity S 1 τ * Z.zw ρ τ +
        2 * itoCorrection M.noiseW ρ * Z.zw ρ τ - M.coupling S Z 2 ρ τ)
      T 0 0 ∧
    IsPathwiseTransport T (fun ρ τ => -noiseExponent M.noiseP B ρ τ) (itoCorrection M.noiseP) Z.zp
      (fun ρ τ => -(M.cellVelocity S ρ τ * radialDeriv Z.zp ρ τ) -
        M.cellVelocityDiv S ρ τ * Z.zp ρ τ + 2 * itoCorrection M.noiseP ρ * Z.zp ρ τ -
        (M.coupling S Z 3 ρ τ + W.penaltyP * S.p ρ τ))
      T 0 ∧
    IsPathwiseTransport T (fun ρ τ => -noiseExponent M.noiseQ B ρ τ) (itoCorrection M.noiseQ) Z.zq
      (fun ρ τ => -(M.cellVelocity S ρ τ * radialDeriv Z.zq ρ τ) -
        M.cellVelocityDiv S ρ τ * Z.zq ρ τ + 2 * itoCorrection M.noiseQ ρ * Z.zq ρ τ -
        (M.coupling S Z 4 ρ τ + W.penaltyQ * S.q ρ τ))
      T 0 ∧
    IsPathwiseTransport T (fun ρ τ => -noiseExponent M.noiseA B ρ τ) (itoCorrection M.noiseA) Z.za
      (fun ρ τ => -(M.cellVelocity S ρ τ * radialDeriv Z.za ρ τ) -
        M.cellVelocityDiv S ρ τ * Z.za ρ τ + 2 * itoCorrection M.noiseA ρ * Z.za ρ τ -
        M.coupling S Z 5 ρ τ)
      T 0 ∧
    IsPathwiseScalar T (fun τ => -M.radiusNoise B τ) M.radiusCorrection Z.zη
      (fun τ => 2 * M.radiusCorrection * Z.zη τ - M.radiusForcing S Z τ) T 0

/-! ## The optimal control problem -/

/-- **Projection formulas of the optimal control.** On `[0, 1] × [0, T]`,
`u₁ = 𝓕₁(-z_c + r₁*)` and `u₂ = 𝓕₂(-z_w + r₂*)`, and on `[0, T]`,
`c̄ = 𝓕₃(D₁ ∂_ρ z_c(1, ·) + r₃*)` and `w̄ = 𝓕₄(D₂ ∂_ρ z_w(1, ·) + r₄*)`, where `𝓕ᵢ` clips to
`[lᵢ*, lᵢ**]` pointwise and `∂_ρ z(1, τ)` is the one-sided radial derivative at the sphere.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.4, equations (87)–(89). -/
def SatisfiesProjection (W : CostData) (Bd : ControlBounds) (T : ℝ) (u : Control)
    (Z : Adjoint) : Prop :=
  (∀ ρ ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc 0 T,
      u.u₁ ρ τ = clip (Bd.l₁ ρ τ) (Bd.L₁ ρ τ) (-Z.zc ρ τ + W.r₁ ρ τ) ∧
        u.u₂ ρ τ = clip (Bd.l₂ ρ τ) (Bd.L₂ ρ τ) (-Z.zw ρ τ + W.r₂ ρ τ)) ∧
    ∀ τ ∈ Icc 0 T,
      u.cb τ = clip (Bd.l₃ τ) (Bd.L₃ τ) (M.D₁ * radialDeriv Z.zc 1 τ + W.r₃ τ) ∧
        u.wb τ = clip (Bd.l₄ τ) (Bd.L₄ τ) (M.D₂ * radialDeriv Z.zw 1 τ + W.r₄ τ)

/-- **Pathwise optimal control.** Along the sample path `B`, on the horizon `T` with exponent
`p`, the control `u` is admissible, has a pathwise state `S`, and its cost
`J(u) = J(p, q, u₁, u₂, c̄, w̄)` is at most the cost of every admissible control `u'` with any of
its pathwise states `S'`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, the problem SOCP before equation (53). -/
def IsOptimalControl (I : InitialData) (W : CostData) (Bd : ControlBounds)
    (B : ℝ → Fin (m + 1) → ℝ) (p T : ℝ) (u : Control) : Prop :=
  u.Admissible T p Bd ∧ ∃ S, M.IsPathwiseState I B p T u S ∧
    ∀ u' S', u'.Admissible T p Bd → M.IsPathwiseState I B p T u' S' →
      cost W T S.p S.q u.u₁ u.u₂ u.cb u.wb ≤ cost W T S'.p S'.q u'.u₁ u'.u₂ u'.cb u'.wb

end TumourModel

/-! ## Hypotheses of the source -/

/-- **Hypotheses of the stochastic tumour control theorems.** For a Hölder exponent `0 < α < 1`
and an exponent `p > 5`:
* (Assumption 3.1 A) the rates `K₁, K₂, K₃, K₄, K_A, K_B, K_D, K_P, K_Q, G₁, G₂` are `C²`;
* (Assumption 3.1 B) the initial densities `p₀, q₀, a₀` are `C¹`;
* (Assumption 3.1 C) the nutrient and drug data on the parabolic boundary of the unit-ball
  cylinder are traces of functions `Ψ, Ψ₁ ∈ C^{2+α, 1+α/2}` on each closed cylinder
  `{|x| ≤ 1} × [0, T]` of `ℝ³ × ℝ`: `c₀(|x|) = Ψ(x, 0)`, `c₁(τ) = Ψ(x, τ)` for `|x| = 1`, and
  likewise `w₀`, `w₁` with `Ψ₁`; these data are nonnegative;
* (Assumption 3.1 D) every noise coefficient `hʲᵢ` is `C²` with `∂_ρ hʲᵢ(0) = hʲᵢ(1) = 0`;
* (initial conditions (30)) `0 ≤ c₀ ≤ c₁(0)`, `0 ≤ w₀ ≤ w₁(0)` on `[0, 1]`,
  `∂_ρ c₀(0) = ∂_ρ w₀(0) = 0`, `c₀(1) = c₁(0)`, `w₀(1) = w₁(0)`, and `p₀, q₀, a₀ ≥ 0` with
  `p₀ + q₀ + a₀ = N` on `[0, 1]`;
* the initial radius `η₀` is positive;
* (control data) `r₁*, r₂*, l₁*, l₁**, l₂*, l₂** ∈ C^{2+α, 1+α/2}([0, 1] × [0, T])` and
  `r₃*, r₄*, l₃*, l₃**, l₄*, l₄** ∈ C^{1+α/2}[0, T]` for every `T > 0`, with
  `l₃*(0) = l₃**(0) = l₄*(0) = l₄**(0) = 0`, and the bounds are ordered, `lᵢ* ≤ lᵢ**`, as the
  admissible sets and the clipping operators presume.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Assumption 3.1, equation (30) and Section 4, equations (53)–(56). -/
structure Hypotheses {m : ℕ} (M : TumourModel m) (I : InitialData) (W : CostData)
    (Bd : ControlBounds) (α p : ℝ) : Prop where
  /-- The Hölder exponent is positive. -/
  α_pos : 0 < α
  /-- The Hölder exponent is less than one. -/
  α_lt_one : α < 1
  /-- The Sobolev exponent exceeds five. -/
  five_lt_p : 5 < p
  /-- The initial radius is positive. -/
  η₀_pos : 0 < I.η₀
  /-- Assumption 3.1 A: the rates are twice continuously differentiable. -/
  rates_smooth : ContDiff ℝ 2 M.K₁ ∧ ContDiff ℝ 2 M.K₂ ∧ ContDiff ℝ 2 M.K₃ ∧ ContDiff ℝ 2 M.K₄ ∧
    ContDiff ℝ 2 M.KA ∧ ContDiff ℝ 2 M.KB ∧ ContDiff ℝ 2 M.KD ∧ ContDiff ℝ 2 M.KP ∧
    ContDiff ℝ 2 M.KQ ∧ ContDiff ℝ 2 M.G₁ ∧ ContDiff ℝ 2 M.G₂
  /-- Assumption 3.1 B: the initial densities are continuously differentiable. -/
  cells_smooth : ContDiff ℝ 1 I.p₀ ∧ ContDiff ℝ 1 I.q₀ ∧ ContDiff ℝ 1 I.a₀
  /-- Assumption 3.1 C for the nutrient: its parabolic-boundary data are traces of `Ψ`. -/
  nutrient_trace : ∃ Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ,
    (∀ T > 0, HolderParabolicTwo α (Metric.closedBall 0 1 ×ˢ Icc 0 T) Ψ) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, Ψ (x, 0) = I.c₀ ‖x‖) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → ∀ τ, 0 ≤ τ → Ψ (x, τ) = I.c₁ τ
  /-- Assumption 3.1 C for the drug: its parabolic-boundary data are traces of `Ψ₁`. -/
  drug_trace : ∃ Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ,
    (∀ T > 0, HolderParabolicTwo α (Metric.closedBall 0 1 ×ˢ Icc 0 T) Ψ) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, Ψ (x, 0) = I.w₀ ‖x‖) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → ∀ τ, 0 ≤ τ → Ψ (x, τ) = I.w₁ τ
  /-- Assumption 3.1 C: the boundary data are nonnegative. -/
  boundary_nonneg : ∀ τ, 0 ≤ τ → 0 ≤ I.c₁ τ ∧ 0 ≤ I.w₁ τ
  /-- Assumption 3.1 D: the noise coefficients are `C²` with `∂_ρ hʲᵢ(0) = hʲᵢ(1) = 0`. -/
  noise_smooth : ∀ i, (ContDiff ℝ 2 (M.noiseC i) ∧ deriv (M.noiseC i) 0 = 0 ∧ M.noiseC i 1 = 0) ∧
    (ContDiff ℝ 2 (M.noiseW i) ∧ deriv (M.noiseW i) 0 = 0 ∧ M.noiseW i 1 = 0) ∧
    (ContDiff ℝ 2 (M.noiseP i) ∧ deriv (M.noiseP i) 0 = 0 ∧ M.noiseP i 1 = 0) ∧
    (ContDiff ℝ 2 (M.noiseQ i) ∧ deriv (M.noiseQ i) 0 = 0 ∧ M.noiseQ i 1 = 0) ∧
    (ContDiff ℝ 2 (M.noiseA i) ∧ deriv (M.noiseA i) 0 = 0 ∧ M.noiseA i 1 = 0)
  /-- Initial condition (30): `0 ≤ c₀ ≤ c₁(0)`. -/
  nutrient_initial : ∀ ρ ∈ Icc (0 : ℝ) 1, 0 ≤ I.c₀ ρ ∧ I.c₀ ρ ≤ I.c₁ 0
  /-- Initial condition (30): `0 ≤ w₀ ≤ w₁(0)`. -/
  drug_initial : ∀ ρ ∈ Icc (0 : ℝ) 1, 0 ≤ I.w₀ ρ ∧ I.w₀ ρ ≤ I.w₁ 0
  /-- Initial condition (30): `∂_ρ c₀(0) = ∂_ρ w₀(0) = 0`. -/
  initial_flux : derivWithin I.c₀ (Icc 0 1) 0 = 0 ∧ derivWithin I.w₀ (Icc 0 1) 0 = 0
  /-- Initial condition (30): `c₀(1) = c₁(0)` and `w₀(1) = w₁(0)`. -/
  initial_compat : I.c₀ 1 = I.c₁ 0 ∧ I.w₀ 1 = I.w₁ 0
  /-- Initial condition (30): nonnegative densities adding up to `N`. -/
  cells_initial : ∀ ρ ∈ Icc (0 : ℝ) 1, 0 ≤ I.p₀ ρ ∧ 0 ≤ I.q₀ ρ ∧ 0 ≤ I.a₀ ρ ∧
    I.p₀ ρ + I.q₀ ρ + I.a₀ ρ = M.N
  /-- The interior targets and bounds lie in `C^{2+α, 1+α/2}([0, 1] × [0, T])`. -/
  interior_data : ∀ T > 0,
    HolderParabolicTwo α (Icc 0 1 ×ˢ Icc 0 T) (Function.uncurry W.r₁) ∧
      HolderParabolicTwo α (Icc 0 1 ×ˢ Icc 0 T) (Function.uncurry W.r₂) ∧
      HolderParabolicTwo α (Icc 0 1 ×ˢ Icc 0 T) (Function.uncurry Bd.l₁) ∧
      HolderParabolicTwo α (Icc 0 1 ×ˢ Icc 0 T) (Function.uncurry Bd.L₁) ∧
      HolderParabolicTwo α (Icc 0 1 ×ˢ Icc 0 T) (Function.uncurry Bd.l₂) ∧
      HolderParabolicTwo α (Icc 0 1 ×ˢ Icc 0 T) (Function.uncurry Bd.L₂)
  /-- The boundary targets and bounds lie in `C^{1+α/2}[0, T]`. -/
  boundary_data : ∀ T > 0, HolderOne (α / 2) T W.r₃ ∧ HolderOne (α / 2) T W.r₄ ∧
    HolderOne (α / 2) T Bd.l₃ ∧ HolderOne (α / 2) T Bd.L₃ ∧ HolderOne (α / 2) T Bd.l₄ ∧
    HolderOne (α / 2) T Bd.L₄
  /-- The boundary bounds vanish at `τ = 0`. -/
  bounds_start : Bd.l₃ 0 = 0 ∧ Bd.L₃ 0 = 0 ∧ Bd.l₄ 0 = 0 ∧ Bd.L₄ 0 = 0
  /-- The lower bounds are at most the upper bounds. -/
  bounds_ordered : (∀ ρ ∈ Icc (0 : ℝ) 1, ∀ τ, 0 ≤ τ → Bd.l₁ ρ τ ≤ Bd.L₁ ρ τ ∧
      Bd.l₂ ρ τ ≤ Bd.L₂ ρ τ) ∧ ∀ τ, 0 ≤ τ → Bd.l₃ τ ≤ Bd.L₃ τ ∧ Bd.l₄ τ ≤ Bd.L₄ τ

/-! ## Lipschitz bounds on differences -/

/-- **Bounded control differences on `[0, τ]`.** The interior sources of `u`, `u'` differ by at
most `δ₁`, `δ₂` on `[0, 1] × [0, τ]` and the boundary supplies by at most `δ₃`, `δ₄` on
`[0, τ]`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.1 and Definition 2.4. -/
def Control.DiffBounded (τ : ℝ) (u u' : Control) (δ₁ δ₂ δ₃ δ₄ : ℝ) : Prop :=
  (∀ ρ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 τ,
      |u.u₁ ρ s - u'.u₁ ρ s| ≤ δ₁ ∧ |u.u₂ ρ s - u'.u₂ ρ s| ≤ δ₂) ∧
    ∀ s ∈ Icc 0 τ, |u.cb s - u'.cb s| ≤ δ₃ ∧ |u.wb s - u'.wb s| ≤ δ₄

/-- **Sum of the sup-norms of state differences on `[0, τ]`.** For states `S`, `S'`, the sum
`‖c - c'‖ + ‖w - w'‖ + ‖p - p'‖ + ‖q - q'‖ + ‖a - a'‖ + ‖η - η'‖` of sup-norms over
`[0, 1] × [0, τ]` (over `[0, τ]` for `η`) is at most `b`; each norm is sampled at its own point.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.1 and Definition 2.4. -/
def State.DiffSumLE (τ : ℝ) (S S' : State) (b : ℝ) : Prop :=
  ∀ z₁ ∈ rectangle τ, ∀ z₂ ∈ rectangle τ, ∀ z₃ ∈ rectangle τ, ∀ z₄ ∈ rectangle τ,
    ∀ z₅ ∈ rectangle τ, ∀ s ∈ Icc 0 τ,
      |S.c z₁.1 z₁.2 - S'.c z₁.1 z₁.2| + |S.w z₂.1 z₂.2 - S'.w z₂.1 z₂.2| +
        |S.p z₃.1 z₃.2 - S'.p z₃.1 z₃.2| + |S.q z₄.1 z₄.2 - S'.q z₄.1 z₄.2| +
        |S.a z₅.1 z₅.2 - S'.a z₅.1 z₅.2| + |S.η s - S'.η s| ≤ b

/-- **Control differences dominated by a time profile.** For every `s ∈ [0, T]`, the sum of the
sup-norms over `ρ ∈ [0, 1]` of the control differences at time `s`,
`‖u₁ - u₁'‖ + ‖u₂ - u₂'‖ + |c̄ - c̄'| + |w̄ - w̄'|`, is at most `g(s)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.3 and Definition 2.4. -/
def Control.DiffProfile (T : ℝ) (u u' : Control) (g : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc 0 T, ∀ ρ₁ ∈ Icc (0 : ℝ) 1, ∀ ρ₂ ∈ Icc (0 : ℝ) 1,
    |u.u₁ ρ₁ s - u'.u₁ ρ₁ s| + |u.u₂ ρ₂ s - u'.u₂ ρ₂ s| + |u.cb s - u'.cb s| +
      |u.wb s - u'.wb s| ≤ g s

/-- **Sum of the sup-norms of adjoint differences at time `τ`.** For adjoint states `Z`, `Z'`,
the sum of the sup-norms over `ρ ∈ [0, 1]` of `z_c - z_c'`, `z_w - z_w'`, `z_p - z_p'`,
`z_q - z_q'`, `z_a - z_a'` at time `τ`, plus `|z_η(τ) - z_η'(τ)|`, raised to the power `k`, is at
most `b`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 4.3 and Definition 2.4. -/
def Adjoint.DiffPowLE (τ k : ℝ) (Z Z' : Adjoint) (b : ℝ) : Prop :=
  ∀ ρ₁ ∈ Icc (0 : ℝ) 1, ∀ ρ₂ ∈ Icc (0 : ℝ) 1, ∀ ρ₃ ∈ Icc (0 : ℝ) 1, ∀ ρ₄ ∈ Icc (0 : ℝ) 1,
    ∀ ρ₅ ∈ Icc (0 : ℝ) 1,
      (|Z.zc ρ₁ τ - Z'.zc ρ₁ τ| + |Z.zw ρ₂ τ - Z'.zw ρ₂ τ| + |Z.zp ρ₃ τ - Z'.zp ρ₃ τ| +
        |Z.zq ρ₄ τ - Z'.zq ρ₄ τ| + |Z.za ρ₅ τ - Z'.za ρ₅ τ| + |Z.zη τ - Z'.zη τ|) ^ k ≤ b

end

end Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumour
