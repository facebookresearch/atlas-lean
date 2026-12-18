/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Wanted: equilibrium-set stability of the acute target-cell-limited model

Uninfected target cells `U`, infected cells `I` and free virus `V` of an acute infection evolve
by `U' = -β U V`, `I' = β U V - δ I`, `V' = p I - c V` (`field`), on the nonnegative orthant
`X`. Every point `(U_s, 0, 0)` is an equilibrium. With the critical target-cell level
`U_c = δ c / (β p)` (`criticalLevel`), the statement `equilibrium_set_stability` gives the
eigenvalues of the linearization at `(U_s, 0, 0)`, the convergence of every infected
trajectory to an infection-free state, the Lyapunov stability of each equilibrium with
`U_s < U_c` and the attraction of every state of `X` but the equilibria with `U_s ≥ U_c` to one
of them, the absence of an asymptotically stable single equilibrium, and the viral-spread
threshold `U(0) > U_c`.

## References

* P. Abuin, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
  *Characterization of SARS-CoV-2 dynamics in the host*, Annual Reviews in Control 50 (2020),
  457–468, Equations (2.1)–(2.8), Definitions 1–3, Theorem 2.1, Property 1, Theorems 3.1–3.3
  and Theorem 4.1, https://doi.org/10.1016/j.arcontrol.2020.09.008.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.Epidemiology.AcuteTargetCellLimitedWanted

/-- **The acute target-cell-limited model.** The right-hand side of `U' = -β U V`,
`I' = β U V - δ I`, `V' = p I - c V` at the state `x = (U, I, V)` (`x 0 = U` uninfected target
cells, `x 1 = I` infected cells, `x 2 = V` free virus), with infection rate `β`, infected-cell
death rate `δ`, virion production rate `p` and virion clearance rate `c`.

Source: P. Abuin, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González, Annual
Reviews in Control 50 (2020), 457–468, Equation (2.1). -/
def field (β δ p c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(β * x 0 * x 2), β * x 0 * x 2 - δ * x 1, p * x 1 - c * x 2]

/-- **Critical target-cell level.** `U_c = δ c / (β p)`, the level of uninfected target cells
below which the instantaneous within-host reproduction number `β p U / (c δ) = U / U_c` is below
`1`.

Source: P. Abuin, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González, Annual
Reviews in Control 50 (2020), 457–468, Definition 3, Equation (2.6). -/
noncomputable def criticalLevel (β δ p c : ℝ) : ℝ := δ * c / (β * p)

/-- **Equilibrium-set stability of the acute target-cell-limited model.** Let `β, δ, p, c > 0`,
let `F` be the right-hand side of `U' = -β U V`, `I' = β U V - δ I`, `V' = p I - c V` on states
`x = (U, I, V) ∈ ℝ³`, let `X` be the nonnegative orthant `U, I, V ≥ 0`, and let
`U_c = δ c / (β p)`. A forward solution is a curve `x` with `x' = F(x)` at every time `t ≥ 0`.
Then:

* (linearization) for every `U_s ≥ 0`, the real eigenvalues of the derivative of `F` at
  `(U_s, 0, 0)` are exactly `0` and
  `λ± = (-(c + δ) ± √((c + δ)² + 4 c δ (U_s / U_c - 1))) / 2`; if `U_s < U_c` then `λ+ < 0` and
  `λ- < 0`, and if `U_s > U_c` then `λ+ > 0`;
* (equilibria) `F(U_s, 0, 0) = 0` for every real `U_s`;
* (convergence) every forward solution with `x(0) ∈ X`, `U(0) > 0` and `V(0) > 0` has `U`
  antitone on `[0, ∞)` with a limit `U_∞ < U(0)`, and `I(t) → 0` and `V(t) → 0`;
* (stability) for every `U_s ∈ [0, U_c)`, the equilibrium `(U_s, 0, 0)` is Lyapunov stable
  relative to `X`: for every `ε > 0` there is `r > 0` such that every forward solution with
  `x(0) ∈ X` and `‖x(0) - (U_s, 0, 0)‖ < r` satisfies `‖x(t) - (U_s, 0, 0)‖ < ε` for all `t ≥ 0`
  (in the sup norm of `ℝ³`);
* (attraction) every forward solution with `x(0) ∈ X` that does not start at an equilibrium
  `(U_s, 0, 0)` with `U_s ≥ U_c` converges to an equilibrium `(U_∞, 0, 0)` with
  `0 ≤ U_∞ < U_c`; as each point of `{(U, 0, 0) : 0 ≤ U < U_c}` is the limit of its own
  constant solution, this set is the smallest set `A` such that every such solution converges to
  a point of `A`;
* (no single attractor) no equilibrium `(U_s, 0, 0)` with `U_s ≥ 0` attracts the infected states
  near it: for every `r > 0` some forward solution with `x(0) ∈ X`, `U(0) > 0`, `V(0) > 0` and
  `‖x(0) - (U_s, 0, 0)‖ < r` does not converge to `(U_s, 0, 0)`;
* (viral spread) every forward solution with `U(0) > 0`, `I(0) = 0` and `V(0) > 0` along which
  the viral load increases at some time `t > 0`, `p I(t) - c V(t) > 0`, has `U(0) > U_c`, that
  is, `R₀ = β p U(0) / (c δ) > 1`.

Source: P. Abuin, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Characterization of SARS-CoV-2 dynamics in the host*, Annual Reviews in Control 50 (2020),
457–468, Section 2.1 (the Jacobian and its eigenvalues), Property 1, Theorems 3.1–3.3, and
Theorems 2.1 and 4.1. The source proves the attraction for `U(0) > 0` and `V(0) > 0` (its set
`𝓧`, Equation (2.3), Theorems 3.1 and 3.3). The source does not prove it for the other initial
states of the domain (`U(0) = 0`, or `V(0) = 0`, or an equilibrium with `U_s < U_c`). -/
theorem_wanted equilibrium_set_stability {β δ p c : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hp : 0 < p)
    (hc : 0 < c) :
    (∀ Us : ℝ, 0 ≤ Us →
      (∀ z : ℝ, Module.End.HasEigenvalue
          (fderiv ℝ (field β δ p c) ![Us, 0, 0] : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) z ↔
        z = 0 ∨
        z = (-(c + δ) + √((c + δ) ^ 2 + 4 * c * δ * (Us / criticalLevel β δ p c - 1))) / 2 ∨
        z = (-(c + δ) - √((c + δ) ^ 2 + 4 * c * δ * (Us / criticalLevel β δ p c - 1))) / 2) ∧
      (Us < criticalLevel β δ p c →
        (-(c + δ) + √((c + δ) ^ 2 + 4 * c * δ * (Us / criticalLevel β δ p c - 1))) / 2 < 0 ∧
        (-(c + δ) - √((c + δ) ^ 2 + 4 * c * δ * (Us / criticalLevel β δ p c - 1))) / 2 < 0) ∧
      (criticalLevel β δ p c < Us →
        0 < (-(c + δ) + √((c + δ) ^ 2 + 4 * c * δ * (Us / criticalLevel β δ p c - 1))) / 2)) ∧
    (∀ Us : ℝ, field β δ p c ![Us, 0, 0] = 0) ∧
    (∀ x : ℝ → Fin 3 → ℝ, MathlibExt.Analysis.ODE.IsForwardSolution (field β δ p c) x →
      (∀ i, 0 ≤ x 0 i) → 0 < x 0 0 → 0 < x 0 2 →
      AntitoneOn (fun t => x t 0) (Set.Ici 0) ∧
      (∃ Uinf < x 0 0, Tendsto (fun t => x t 0) atTop (𝓝 Uinf)) ∧
      Tendsto (fun t => x t 1) atTop (𝓝 0) ∧ Tendsto (fun t => x t 2) atTop (𝓝 0)) ∧
    (∀ Us : ℝ, 0 ≤ Us → Us < criticalLevel β δ p c →
      ∀ ε > 0, ∃ r > 0, ∀ x : ℝ → Fin 3 → ℝ,
        MathlibExt.Analysis.ODE.IsForwardSolution (field β δ p c) x → (∀ i, 0 ≤ x 0 i) →
        ‖x 0 - ![Us, 0, 0]‖ < r → ∀ t, 0 ≤ t → ‖x t - ![Us, 0, 0]‖ < ε) ∧
    (∀ x : ℝ → Fin 3 → ℝ, MathlibExt.Analysis.ODE.IsForwardSolution (field β δ p c) x →
      (∀ i, 0 ≤ x 0 i) → (∀ Us : ℝ, criticalLevel β δ p c ≤ Us → x 0 ≠ ![Us, 0, 0]) →
      ∃ Uinf, 0 ≤ Uinf ∧ Uinf < criticalLevel β δ p c ∧ Tendsto x atTop (𝓝 ![Uinf, 0, 0])) ∧
    (∀ Us : ℝ, 0 ≤ Us → ∀ r > 0, ∃ x : ℝ → Fin 3 → ℝ,
      MathlibExt.Analysis.ODE.IsForwardSolution (field β δ p c) x ∧ (∀ i, 0 ≤ x 0 i) ∧
        0 < x 0 0 ∧ 0 < x 0 2 ∧ ‖x 0 - ![Us, 0, 0]‖ < r ∧ ¬ Tendsto x atTop (𝓝 ![Us, 0, 0])) ∧
    (∀ x : ℝ → Fin 3 → ℝ, MathlibExt.Analysis.ODE.IsForwardSolution (field β δ p c) x →
      0 < x 0 0 → x 0 1 = 0 → 0 < x 0 2 →
      (∃ t > 0, 0 < p * x t 1 - c * x t 2) → criticalLevel β δ p c < x 0 0)

end WantedExt.Biology.Epidemiology.AcuteTargetCellLimitedWanted
