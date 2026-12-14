/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A stochastic climate–economy model with reserves and damages

The model of Barnett, Brock and Hansen. Uncertainty comes from an `m`-dimensional
standard Brownian motion, and `Z` is an exogenous forcing process. Output follows
the AK technology `C + I + J = α K`, where `C` is consumption, `I` investment in
capital and `J` investment in discovering new fossil reserves. Capital `K` and
reserves `R` evolve by

`dK = K [ζ_K(Z) dt + φ₀ log(1 + φ₁ I/K) dt + σ_K · dW]`,
`dR = -E dt + ψ₀ R^(1-ψ₁) J^ψ₁ dt + R σ_R · dW`,

with `E` carbon emissions. Cumulative emissions satisfy `dF = E dt`, and temperature
is approximated by `T - T₀ ≈ β F`. The logarithm of damages is
`log D = Γ(β F) + ζ_D(Z) · (F, 1)`, and in the source's illustration `Γ` is the
quadratic `γ₁ y + γ₂ y²/2`, with an extra `γ₂⁺ (y - γ̄)²/2` beyond the threshold `γ̄`.
The instantaneous contribution to social utility is
`δ(1 - κ)(log C - log D) + δκ log E`.

## Main definitions

`Params` carries the scalar parameters with the source's sign conditions.
`capitalDrift`, `capitalDiffusion`, `reservesDrift` and `reservesDiffusion` are the
coefficients of the two state equations, and `IsHotelling` is the special case
`J ≡ 0`, `σ_R = 0`. `damageExponent` is the illustration's `Γ`, `logDamages` the
logarithm of damages and `flowUtility` the instantaneous contribution to social
utility.

`Model` collects the composite state equation: the state `x` of dimension `n ≥ 4`
has `logCapital`, `logReserves`, `logDamages'` and `cumulativeEmissions` as its
first four coordinates and the forcing process in the rest, the drift `μ_X(x, a)`
depends on the action `a = (i, j, e)`, and the diffusion matrix `σ_X(x)` has
`σ_X(x)' σ_X(x)` nonsingular. `Action.Admissible` is the constraint set
`{(i, j, e) : α - i - j > 0, 1 + φ₁ i > 0, j > 0, e > 0}`, which is the page's
reading of the source's unspecified `𝒜`, matching the interior optimality
conditions. `hamiltonian` is the expression maximized in the source's
Hamilton–Jacobi–Bellman equation, with `hessian` for its second-order term, and
`IsHJBSolution V` says that at every state the admissible maximum of the
Hamiltonian is attained and equal to zero, which is that equation.

The social cost of carbon, which the page names as the marginal rate of
substitution between emissions and consumption, is not defined here: the source
reads it off the first-order conditions of this problem, which are a separate
result.

## References

* M. Barnett, W. Brock and L. P. Hansen, "Pricing uncertainty induced by climate
  change", *Review of Financial Studies* 33(3):1024–1066, 2020,
  https://doi.org/10.1093/rfs/hhz144; authors' final main text (author website
  file dated January 30, 2020): Section 2 (state evolution, Remark 2.1, the
  climate approximation, consumption damages and their parametrization) and
  Section 3 (the HJB equation (4)).
-/

@[expose] public section

namespace Domains.Economics.StochasticClimateEconomy

open scoped Matrix

/-- **Parameters of the stochastic climate–economy model.** `α` is the AK
productivity, `φ₀` and `φ₁` the capital adjustment parameters, `ψ₀` and `ψ₁` the
exploration parameters, `δ` the subjective discount rate, `κ` the weight of
emissions in instantaneous utility, `β` the climate sensitivity, and `σ_K`, `σ_R`
the exposures of capital and reserves to the `m`-dimensional Brownian motion. The
sign conditions are the source's: `α > 0`, `0 < φ₀ < 1`, `φ₁ > 1`, `ψ₀ > 0`,
`0 < ψ₁ < 1`, `δ > 0` and `0 < κ < 1`. -/
structure Params (m : ℕ) where
  /-- Productivity of the AK technology. -/
  α : ℝ
  /-- Scale of the capital adjustment term. -/
  φ₀ : ℝ
  /-- Curvature of the capital adjustment term. -/
  φ₁ : ℝ
  /-- Scale of the exploration term in the reserves equation. -/
  ψ₀ : ℝ
  /-- Exponent of exploration investment in the reserves equation. -/
  ψ₁ : ℝ
  /-- Subjective discount rate. -/
  δ : ℝ
  /-- Weight of emissions in the instantaneous utility. -/
  κ : ℝ
  /-- Climate sensitivity relating temperature to cumulative emissions. -/
  β : ℝ
  /-- Exposure of capital to the Brownian motion. -/
  σK : EuclideanSpace ℝ (Fin m)
  /-- Exposure of reserves to the Brownian motion. -/
  σR : EuclideanSpace ℝ (Fin m)
  /-- The AK technology is productive. -/
  hα : 0 < α
  /-- The adjustment scale is positive. -/
  hφ₀ : 0 < φ₀
  /-- The adjustment scale is below one. -/
  hφ₀' : φ₀ < 1
  /-- The adjustment curvature exceeds one. -/
  hφ₁ : 1 < φ₁
  /-- Exploration is productive. -/
  hψ₀ : 0 < ψ₀
  /-- The exploration exponent is positive. -/
  hψ₁ : 0 < ψ₁
  /-- The exploration exponent is below one. -/
  hψ₁' : ψ₁ < 1
  /-- The discount rate is positive. -/
  hδ : 0 < δ
  /-- Emissions carry positive weight in utility. -/
  hκ : 0 < κ
  /-- Material consumption carries positive weight in utility. -/
  hκ' : κ < 1

namespace Params

variable {m : ℕ} (P : Params m)

/-- **Drift of capital.** The `dt` coefficient of
`dK = K [ζ_K(Z) dt + φ₀ log(1 + φ₁ I/K) dt + σ_K · dW]`, at capital `K`,
investment `I` and realized forcing drift `ζK`. -/
noncomputable def capitalDrift (ζK K I : ℝ) : ℝ :=
  K * (ζK + P.φ₀ * Real.log (1 + P.φ₁ * (I / K)))

/-- **Diffusion of capital.** The `dW` coefficient `K σ_K` of the capital
equation. -/
noncomputable def capitalDiffusion (K : ℝ) : EuclideanSpace ℝ (Fin m) := K • P.σK

/-- **Drift of reserves.** The `dt` coefficient `-E + ψ₀ R^(1-ψ₁) J^ψ₁` of
`dR = -E dt + ψ₀ R^(1-ψ₁) J^ψ₁ dt + R σ_R · dW`, at reserves `R`, exploration
investment `J` and emissions `E`. The powers are real powers. -/
noncomputable def reservesDrift (R J E : ℝ) : ℝ :=
  -E + P.ψ₀ * R ^ (1 - P.ψ₁) * J ^ P.ψ₁

/-- **Diffusion of reserves.** The `dW` coefficient `R σ_R` of the reserves
equation. -/
noncomputable def reservesDiffusion (R : ℝ) : EuclideanSpace ℝ (Fin m) := R • P.σR

/-- **The Hotelling case.** Exploration investment vanishes identically and
reserves carry no Brownian exposure, so that `dR = -E dt`. -/
def IsHotelling (J : ℝ → ℝ) : Prop := (∀ t, J t = 0) ∧ P.σR = 0

/-- **Instantaneous contribution to social utility.**
`δ(1 - κ)(log C - log D) + δκ log E`, at consumption `C`, damages `D` and
emissions `E`. -/
noncomputable def flowUtility (C D E : ℝ) : ℝ :=
  P.δ * (1 - P.κ) * (Real.log C - Real.log D) + P.δ * P.κ * Real.log E

end Params

/-- **The damage exponent of the source's illustration.**
`Γ(y) = γ₁ y + γ₂ y²/2` for `0 ≤ y < γ̄`, and
`Γ(y) = γ₁ y + γ₂ y²/2 + γ₂⁺ (y - γ̄)²/2` for `y ≥ γ̄`, with `γ₂⁺ ≥ 0`. -/
noncomputable def damageExponent (γ₁ γ₂ γ₂plus γbar y : ℝ) : ℝ :=
  γ₁ * y + γ₂ * y ^ 2 / 2 + if y < γbar then 0 else γ₂plus * (y - γbar) ^ 2 / 2

/-- **The logarithm of damages.** `log D = Γ(β F) + ζ_D(Z) · (F, 1)`, at
cumulative emissions `F`, climate sensitivity `β`, damage exponent `Γ` and the
two-dimensional realized value `ζD` of the forcing's damage loading. -/
noncomputable def logDamages (Γ : ℝ → ℝ) (β : ℝ) (ζD : Fin 2 → ℝ) (F : ℝ) : ℝ :=
  Γ (β * F) + (ζD 0 * F + ζD 1)

/-- **An action of the planner.** The investment ratios `i = I/K` and `j = J/K`
and the emissions ratio `e = E/R`. -/
structure Action where
  /-- Investment in productive capital, as a ratio to capital. -/
  i : ℝ
  /-- Investment in exploration, as a ratio to capital. -/
  j : ℝ
  /-- Emissions, as a ratio to the reserve stock. -/
  e : ℝ

/-- **The constraint set.** The source leaves its constraint set `𝒜` unspecified;
this is the page's reading of it, `α - i - j > 0`, `1 + φ₁ i > 0`, `j > 0` and
`e > 0`, which matches the interior optimality conditions: consumption
`α - i - j` and emissions are positive, and the logarithm in the capital
adjustment term is defined. -/
def Action.Admissible {m : ℕ} (P : Params m) (a : Action) : Prop :=
  0 < P.α - a.i - a.j ∧ 0 < 1 + P.φ₁ * a.i ∧ 0 < a.j ∧ 0 < a.e

/-- **The composite state equation.** The state has dimension `n ≥ 4`, carrying
`log K`, `log R`, `log D` and `F` in its first four coordinates and the forcing
process `Z` in the rest; `μX x a` is its drift under the action `a` and `σX x`
its diffusion matrix against the `m`-dimensional Brownian motion, with
`σ_X(x)' σ_X(x)` nonsingular. -/
structure Model (m n : ℕ) where
  /-- The scalar parameters of the model. -/
  P : Params m
  /-- The state carries `log K`, `log R`, `log D` and `F` besides the forcing. -/
  hn : 4 ≤ n
  /-- The drift of the state, as a function of the state and the action. -/
  μX : EuclideanSpace ℝ (Fin n) → Action → EuclideanSpace ℝ (Fin n)
  /-- The diffusion matrix of the state. -/
  σX : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ
  /-- `σ_X(x)' σ_X(x)` is nonsingular at every state. -/
  hσX : ∀ x, ((σX x)ᵀ * σX x).det ≠ 0

namespace Model

variable {m n : ℕ} (M : Model m n)

/-- The realized value `k` of `log K`, the first coordinate of the state. -/
def logCapital (x : EuclideanSpace ℝ (Fin n)) : ℝ := x ⟨0, by have := M.hn; omega⟩

/-- The realized value `r` of `log R`, the second coordinate of the state. -/
def logReserves (x : EuclideanSpace ℝ (Fin n)) : ℝ := x ⟨1, by have := M.hn; omega⟩

/-- The realized value `d` of `log D`, the third coordinate of the state. -/
def logDamages' (x : EuclideanSpace ℝ (Fin n)) : ℝ := x ⟨2, by have := M.hn; omega⟩

/-- The realized value `f` of cumulative emissions `F`, the fourth coordinate of
the state. -/
def cumulativeEmissions (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x ⟨3, by have := M.hn; omega⟩

end Model

/-- **The matrix of second derivatives.** `(∂²V/∂x∂x')(x)`, read off the second
iterated derivative of `V` at `x` in the coordinate directions. -/
noncomputable def hessian {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p q =>
    iteratedFDeriv ℝ 2 V x ![EuclideanSpace.single p 1, EuclideanSpace.single q 1]

/-- **The expression maximized in the Hamilton–Jacobi–Bellman equation.** At the
state `x` and action `a = (i, j, e)`, with `k`, `r` and `d` the realized values of
`log K`, `log R` and `log D`,

`-δ V(x) + δ(1 - κ)[log(α - i - j) + k - d] + δκ(log e + r)`
`  + (∂V/∂x)(x) · μ_X(x, a) + ½ trace[σ_X(x)' (∂²V/∂x∂x')(x) σ_X(x)]`. -/
noncomputable def hamiltonian {m n : ℕ} (M : Model m n)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (a : Action) : ℝ :=
  -M.P.δ * V x
    + M.P.δ * (1 - M.P.κ) * (Real.log (M.P.α - a.i - a.j) + M.logCapital x
      - M.logDamages' x)
    + M.P.δ * M.P.κ * (Real.log a.e + M.logReserves x)
    + fderiv ℝ V x (M.μX x a)
    + ((M.σX x)ᵀ * hessian V x * M.σX x).trace / 2

/-- **The Hamilton–Jacobi–Bellman equation of the planner's problem without
ambiguity.** At every state the maximum of `hamiltonian` over the admissible
actions is attained and equal to zero. -/
def IsHJBSolution {m n : ℕ} (M : Model m n)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x, IsGreatest (Set.image (hamiltonian M V x) {a | a.Admissible M.P}) 0

/-- Below the threshold the damage exponent is the quadratic `γ₁ y + γ₂ y²/2`. -/
theorem damageExponent_of_lt {γ₁ γ₂ γ₂plus γbar y : ℝ} (hy : y < γbar) :
    damageExponent γ₁ γ₂ γ₂plus γbar y = γ₁ * y + γ₂ * y ^ 2 / 2 := by
  simp [damageExponent, hy]

/-- At and beyond the threshold the damage exponent gains the term
`γ₂⁺ (y - γ̄)²/2`. -/
theorem damageExponent_of_ge {γ₁ γ₂ γ₂plus γbar y : ℝ} (hy : γbar ≤ y) :
    damageExponent γ₁ γ₂ γ₂plus γbar y
      = γ₁ * y + γ₂ * y ^ 2 / 2 + γ₂plus * (y - γbar) ^ 2 / 2 := by
  simp [damageExponent, not_lt.2 hy]

/-- In the Hotelling case the reserves equation is `dR = -E dt`: its drift is
`-E` and its diffusion vanishes. -/
theorem reservesDrift_of_hotelling {m : ℕ} {P : Params m} {J : ℝ → ℝ} {t : ℝ}
    (h : P.IsHotelling J) (R E : ℝ) :
    P.reservesDrift R (J t) E = -E ∧ P.reservesDiffusion R = 0 := by
  obtain ⟨hJ, hσ⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Params.reservesDrift, hJ t, Real.zero_rpow (ne_of_gt P.hψ₁)]
    ring
  · rw [Params.reservesDiffusion, hσ, smul_zero]

end Domains.Economics.StochasticClimateEconomy
