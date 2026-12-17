/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.CondensedMatter.GinzburgLandau

open PhyslibExt.CondensedMatter.GinzburgLandau
open Matrix
open scoped ContDiff

/-!
# Stationary points of the Ginzburg–Landau functional

The first Ginzburg–Landau equation, Maxwell's equation with the supercurrent and the natural
boundary conditions, as the conditions for a pair `(ψ, A)` to be a stationary point of
`PhyslibExt.CondensedMatter.GinzburgLandau.freeEnergy`.
-/

namespace WantedExt.Physics

/-- **Stationary points of the Ginzburg–Landau functional.** Let `P` be the parameters of the
model, `ρ : Space → ℝ` smooth with `∇ρ ≠ 0` on `{ρ = 0}`, and `Ω = {ρ < 0}` bounded and connected:
a smooth bounded domain with boundary `{ρ = 0}` and outward unit normal
`n = ∇ρ / |∇ρ|` on it.  Let the applied field `Bₐ` be continuously differentiable and the order
parameter `ψ` and vector potential `A` twice continuously differentiable on all of space.  Then
`(ψ, A)` is a stationary point of `𝒢` on `Ω` (`IsStationary`) if and only if, with
`D = -iħ∇ - q*A`, `B = ∇×A` and `J_s` the supercurrent, the Ginzburg–Landau equations
`αψ + β|ψ|²ψ + D²ψ / (2m*) = 0` and `∇×(B - Bₐ) = μ₀ J_s` hold in `Ω`, and the natural boundary
conditions `n·Dψ = 0` and `(B - Bₐ) × n = 0` hold on `∂Ω`.

The second equation has the applied field inside the curl: it reads `∇×B = μ₀ J_s` when
`∇×Bₐ = 0` in `Ω`, as for a uniform applied field.  Connectedness of `Ω`, part of the notion of a
domain, is not used.

Source: [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
(Eqs. (29)–(32), pp. 5–6, and p. 2 before Eq. (5))][leggett2008ginzburglandau].  The source states
the first equation in general, `αΨ + β|Ψ|²Ψ - γ(∇ - 2ieA/ħ)²Ψ = 0` (Eq. (29)), which with
`γ = ħ²/2m` (p. 1) is the first equation here.  It states the second as Maxwell's equation
`∇²A = μ₀ j` in the gauge `div A = 0` (Eq. (30), with `j` as in Eq. (31)); the sign printed there
is that of `-∇×∇×A`, since `∇×∇×A = -∇²A` in that gauge.  The sentence on p. 2 introducing
Eq. (5) writes `j = ∇×H`, with a right-hand side that prints a single curl, `μ₀⁻¹ (∇×A)`; it is
read here as `∇×B = μ₀ j` for `Bₐ = 0`.  For a closed system it states the first boundary
condition as `n · (iħ∇ - 2eA)Ψ = 0` (Eq. (32), p. 6), printed with `+iħ`, the opposite sign to the
covariant derivative of its Eqs. (4) and (5) and to the one here.  It imposes Eq. (32) because no
current may cross the boundary of a closed system, and does not derive it, or any boundary
condition, from stationarity.  The source does not state the second boundary condition, the
applied field `Bₐ` (in particular inside the curl), or the converse direction. -/
public theorem_wanted ginzburg_landau_stationarity (P : Parameters)
    (ρ : Space → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρ' : ∀ x, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hbdd : Bornology.IsBounded {x | ρ x < 0}) (_hconn : IsConnected {x | ρ x < 0})
    (Bₐ : Space → EuclideanSpace ℝ (Fin 3)) (hBₐ : ContDiff ℝ 1 Bₐ)
    (ψ : Space → ℂ) (A : Space → EuclideanSpace ℝ (Fin 3))
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 2 A) :
    IsStationary P {x | ρ x < 0} Bₐ ψ A ↔
      (∀ x, ρ x < 0 →
        (P.alpha : ℂ) * ψ x + ((P.beta * ‖ψ x‖ ^ 2 : ℝ) : ℂ) * ψ x +
          covariantLaplacian P A ψ x / ((2 * P.mStar : ℝ) : ℂ) = 0) ∧
      (∀ x, ρ x < 0 →
        Space.curl (fun y => Space.curl A y - Bₐ y) x = P.mu0 • supercurrent P ψ A x) ∧
      (∀ x, ρ x = 0 →
        ∑ i, ((‖Space.grad ρ x‖⁻¹ * Space.grad ρ x i : ℝ) : ℂ) *
          covariantDerivative P A ψ i x = 0) ∧
      (∀ x, ρ x = 0 →
        (Space.curl A x - Bₐ x) ⨯ₑ₃ (‖Space.grad ρ x‖⁻¹ • Space.grad ρ x) = 0)

end WantedExt.Physics
