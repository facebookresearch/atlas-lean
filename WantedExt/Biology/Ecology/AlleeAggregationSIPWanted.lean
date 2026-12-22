/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.AlleeAggregationSIP

/-!
# Coexistence window in an eco-epidemiological model with Allee effect and prey aggregation

Statements about the model of `Domains.Biology.Ecology.AlleeAggregationSIP` of susceptible prey
`S`, infected prey `I` and predators `P` with the Allee threshold `L` and the aggregation exponent
`0 < r < 1`:

* `bounded_weakAllee`: for a weak Allee effect (`L ≤ 0`) and `d₂ ≤ d₀`, `d₃ ≤ d₁` the solutions
  with nonnegative initial data are bounded, with `limsup (S + I + P) ≤ Q / μ`;
* `unbounded_strongAllee`: for a strong Allee effect the boundedness can fail, whatever the
  attack rates and conversion efficiencies;
* `transcritical_bifurcation`, `saddleNode_bifurcation`, `hopf_bifurcation`: the bifurcation
  criteria in the Allee threshold `L`.

Nonnegativity of solutions (`Params.IsSolution.nonneg`) and the values of `I*` and `P*` and the
window of `S*` at a coexistence equilibrium (`Params.coexistence_formulas`,
`Params.coexistence_window_iff`) are proved in the `Domains` module.

## Corrections of the source

* Theorem 3.2 of the source states the boundedness for every Allee threshold `-K < L < K` and
  `d₀ > d₂`, `d₁ > d₃`. Its proof drops the term `-(a₀ / K) S I (S - L)` of the growth of the
  susceptible prey, which is negative only for `L ≤ 0`; for `0 < L` the statement fails
  (`unbounded_strongAllee`). The page restricts the boundedness to the weak Allee effect.
* Theorem 5.1 of the source asks `C₁₂ C₂₁ = 0` and `Vᵀ [D W_L U] ≠ 0` at the predator-free
  equilibrium `E₂ = (a₁ / e₀, I₂, 0)` with `I₂ > 0`. At `E₂` the `(S, I)` block of the Jacobian
  matrix is nonsingular (`C₁₂ = 0` would need `S₂ = K` and `L > K`), so the zero eigenvalue is
  `∂W₃/∂P` and `V = e₃`, and `Vᵀ [D W_L U] = 0` identically because `W₃` does not depend on `L`.
  The transversality is stated along the branch `E₂(L)`: `d₃ I₂'(L^{TC}) ≠ 0`.

## References

* K. Antwi-Fordjour, Z. Overton and D. Lee, *Dynamics of diseased-impacted prey populations:
  defense and Allee effect mechanisms*, The European Physical Journal Plus 140 (2025), 675,
  <https://doi.org/10.1140/epjp/s13360-025-06611-7>; preprint arXiv:2505.01952v1, whose numbering is
  used: Theorems 3.1, 3.2, 4.4, 5.1–5.3 and 6.1. The criteria for the bifurcations are those of
  Sotomayor's theorem (L. Perko, *Differential Equations and Dynamical Systems*, §4.2) and of
  Liu's criterion for the Hopf bifurcation (W. M. Liu, J. Math. Anal. Appl. 182 (1994), 250–256).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.AlleeAggregationSIPWanted

open Filter Topology Set
open scoped Matrix
open Domains.Biology.Ecology.AlleeAggregationSIP

/-- **Boundedness for a weak Allee effect.** Let `-K < L ≤ 0`, `d₂ ≤ d₀` and `d₃ ≤ d₁`, and let
`0 < μ ≤ min {a₁, a₂}`. Then
`Q = sup_{S ≥ 0} [a₀ S (1 - S / K) (S - L) + μ S]` is finite, and every solution with nonnegative
initial densities is bounded and satisfies `limsup (S + I + P)(t) ≤ Q / μ`: for every `ε > 0`,
`(S + I + P)(t) ≤ Q / μ + ε` for all large `t`.

Source: Antwi-Fordjour–Overton–Lee (2025), Theorem 3.2 (with the restriction to `L ≤ 0`). -/
theorem_wanted bounded_weakAllee (p : Params) (L : ℝ) (hL : p.IsAllee L) (hL0 : L ≤ 0)
    (h₂ : p.d₂ ≤ p.d₀) (h₃ : p.d₃ ≤ p.d₁) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ p.a₁)
    (hμ₂ : μ ≤ p.a₂) (z : ℝ → Fin 3 → ℝ) (hz : p.IsSolution L z) (h0 : ∀ i, 0 ≤ z 0 i) :
    BddAbove ((fun S : ℝ => p.a₀ * S * (1 - S / p.K) * (S - L) + μ * S) '' Ici 0) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → z t 0 + z t 1 + z t 2 ≤ C) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, z t 0 + z t 1 + z t 2 ≤
        sSup ((fun S : ℝ => p.a₀ * S * (1 - S / p.K) * (S - L) + μ * S) '' Ici 0) / μ + ε

/-- **Boundedness can fail for a strong Allee effect.** For the parameters `a₀ = K = 1`,
`e₀ = 1 / 10` and `a₁ = 1 / 20`, the Allee threshold `L = 9 / 10` (a strong Allee effect) and any
values of the other parameters, there is a solution on `[0, ∞)` with `P ≡ 0`, `S(0) = 4 / 5` and
`I(0) = 1` whose density of infected prey grows at least like `exp (t / 50)`.

Source: the page's correction of Antwi-Fordjour–Overton–Lee (2025), Theorem 3.2. -/
theorem_wanted unbounded_strongAllee (p : Params) (ha₀ : p.a₀ = 1) (hK : p.K = 1)
    (he₀ : p.e₀ = 1 / 10) (ha₁ : p.a₁ = 1 / 20) :
    ∃ z : ℝ → Fin 3 → ℝ, p.IsSolution (9 / 10) z ∧ z 0 = ![4 / 5, 1, 0] ∧
      (∀ t : ℝ, 0 ≤ t → z t 2 = 0) ∧ ∀ t : ℝ, 0 ≤ t → Real.exp (t / 50) ≤ z t 1

/-- **Transcritical bifurcation of the predator-free equilibrium.** Let `-K < L^{TC} < K` and let
`E₂(L) = (S₂, I₂(L), 0)` (`predatorFree`) be the branch of predator-free equilibria with
`I₂(L^{TC}) > 0`, at which the Jacobian matrix has a simple zero eigenvalue (the entry
`∂W₃/∂P = -a₂ + d₂ S₂ʳ + d₃ I₂(L^{TC})`) and no other eigenvalue on the imaginary axis, with the
right null vector `U` and the left null vector `V` (`V` is a multiple of `e₃`). If
`d₃ I₂'(L^{TC}) ≠ 0`, that is `Vᵀ [D W_L U + D² W (U, E₂'(L^{TC}))] ≠ 0` (the transversality along
the branch), and `Vᵀ [D² W(E₂, L^{TC}) (U, U)] ≠ 0`, then `E₂` undergoes a transcritical
bifurcation at `L = L^{TC}`: a second branch of equilibria crosses `E₂(L)` there.

Source: Antwi-Fordjour–Overton–Lee (2025), Theorem 5.1 (Sotomayor's theorem), with the
transversality condition corrected along the branch (see the module doc). -/
theorem_wanted transcritical_bifurcation (p : Params) (Lc : ℝ) (hL : p.IsAllee Lc)
    (hI : 0 < p.predatorFreeI Lc) (U V : Fin 3 → ℝ)
    (hS : IsSimpleZeroPoint p.field Lc (p.predatorFree Lc) U V)
    (h2 : p.d₃ * deriv p.predatorFreeI Lc ≠ 0)
    (h3 : V ⬝ᵥ hess p.field Lc (p.predatorFree Lc) U ≠ 0) :
    HasTranscriticalBifurcation p.field (p.predatorFree Lc) Lc

/-- **Saddle-node bifurcation of the coexistence equilibrium.** Let `E*` be a coexistence
equilibrium at `L = L^{SN} ∈ (-K, K)` whose Jacobian matrix has a simple zero eigenvalue and no
other eigenvalue on the imaginary axis (so `Ω₃(L^{SN}) = 0`, the constant term of the
characteristic polynomial), with the right null vector `U` and the left null vector `V`. If
`Vᵀ W_L(E*, L^{SN}) ≠ 0` and `Vᵀ [D² W(E*, L^{SN}) (U, U)] ≠ 0`, then `E*` undergoes a saddle-node
bifurcation at `L = L^{SN}`.

Source: Antwi-Fordjour–Overton–Lee (2025), Theorem 5.3 (Sotomayor's theorem). -/
theorem_wanted saddleNode_bifurcation (p : Params) (Lsn : ℝ) (hL : p.IsAllee Lsn)
    (E U V : Fin 3 → ℝ) (hE : p.IsCoexistenceEquilibrium Lsn E)
    (hS : IsSimpleZeroPoint p.field Lsn E U V) (hΩ₃ : (jac p.field Lsn E).charpoly.coeff 0 = 0)
    (h1 : V ⬝ᵥ dL p.field Lsn E ≠ 0) (h2 : V ⬝ᵥ hess p.field Lsn E U ≠ 0) :
    HasSaddleNodeBifurcation p.field E Lsn

/-- **Hopf bifurcation of the coexistence equilibrium.** Let `L ↦ E*(L)` be a `C¹` family of
coexistence equilibria near `L^H ∈ (-K, K)`, and `λ³ + Ω₁(L) λ² + Ω₂(L) λ + Ω₃(L)` the
characteristic polynomial of the Jacobian matrix at `E*(L)`. If `Ω₁(L^H) > 0`, `Ω₃(L^H) > 0`,
`Ω₁(L^H) Ω₂(L^H) = Ω₃(L^H)` and `(Ω₁ Ω₂)'(L^H) ≠ Ω₃'(L^H)`, then `E*` undergoes a Hopf
bifurcation at `L = L^H`: for every `δ > 0` there are a parameter within `δ` of `L^H` and a
nonconstant periodic solution within `δ` of `E*(L^H)`.

Source: Antwi-Fordjour–Overton–Lee (2025), Theorem 5.2 (Liu's criterion). -/
theorem_wanted hopf_bifurcation (p : Params) (LH : ℝ) (hL : p.IsAllee LH)
    (Estar : ℝ → Fin 3 → ℝ) (hE : ContDiffAt ℝ 1 Estar LH)
    (hEq : ∀ᶠ L in 𝓝 LH, p.IsCoexistenceEquilibrium L (Estar L)) (Ω₁ Ω₂ Ω₃ : ℝ → ℝ)
    (hΩ₁ : ∀ L, Ω₁ L = (jac p.field L (Estar L)).charpoly.coeff 2)
    (hΩ₂ : ∀ L, Ω₂ L = (jac p.field L (Estar L)).charpoly.coeff 1)
    (hΩ₃ : ∀ L, Ω₃ L = (jac p.field L (Estar L)).charpoly.coeff 0)
    (h1 : 0 < Ω₁ LH) (h3 : 0 < Ω₃ LH) (h13 : Ω₁ LH * Ω₂ LH = Ω₃ LH)
    (hd : deriv (fun L => Ω₁ L * Ω₂ L) LH ≠ deriv Ω₃ LH) :
    HasHopfBifurcation p.field (Estar LH) LH

end WantedExt.Biology.Ecology.AlleeAggregationSIPWanted
