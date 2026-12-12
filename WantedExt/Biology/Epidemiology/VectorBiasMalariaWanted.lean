/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.VectorBiasMalaria
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.ODE.Basic

/-!
# Stability and endemic equilibria in the vector-bias malaria model

The field and the next-generation threshold are defined in
`Domains.Biology.Epidemiology.VectorBiasMalaria`. This module records the nonlinear claims.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation on
malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
https://doi.org/10.1016/j.heliyon.2021.e06824, Sections 2–4.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Domains.Biology.Epidemiology.VectorBiasMalaria

/-- Lyapunov stability tested on every finite forward solution segment of system (1).
For each radius `ε > 0`, some `δ > 0` guarantees that a solution starting within `δ` of
`e` never leaves the `ε`-ball on its solution interval `[0, T]`. -/
def IsLyapunovStable (p : Params) (e : State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (T : ℝ), 0 ≤ T → ∀ x : ℝ → State,
    IsIntegralCurveOn x (fun _ => field p) (Icc 0 T) → dist (x 0) e < δ →
    ∀ t ∈ Icc 0 T, dist (x t) e < ε

/-- For admissible parameters, a forward solution of system (1) with nonnegative
initial coordinates remains nonnegative. Its human and mosquito totals converge to
`Λ_h / μ_h` and `Λ_v / (μ_v + u₂)`, respectively. The bounds in Section 2 of Aldila and
Angelina (2021) are asymptotic: an initial total above its limit need not reach that
limit in finite time. The statement does not assert existence at a singular initial state. -/
theorem_wanted nonneg_and_population_limits {p : Params} (hp : p.Admissible) {x : ℝ → State}
    (hx : IsIntegralCurveOn x (fun _ => field p) (Ici 0)) (hx₀ : 0 ≤ x 0) :
    (∀ t ≥ 0, 0 ≤ x t) ∧
    Tendsto (fun t => x t 0 + x t 1) atTop (𝓝 (p.lambdaH / p.muH)) ∧
    Tendsto (fun t => x t 2 + x t 3) atTop (𝓝 (p.lambdaV / vectorRemoval p))

/-- For admissible parameters and `R₀ < 1`, the disease-free equilibrium is Lyapunov
stable, nearby states admit a forward solution on `[0, ∞)`, and every forward solution
from those states tends to the equilibrium. Aldila and Angelina (2021), Theorem 1. -/
theorem_wanted diseaseFree_locallyAsymptoticallyStable {p : Params} (hp : p.Admissible)
    (hR : reproductionNumber p < 1) :
    IsLyapunovStable p (diseaseFree p) ∧
    ∃ δ > 0,
      (∀ x₀, dist x₀ (diseaseFree p) < δ → ∃ x : ℝ → State,
        x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ => field p) (Ici 0)) ∧
      ∀ x : ℝ → State, IsIntegralCurveOn x (fun _ => field p) (Ici 0) →
        dist (x 0) (diseaseFree p) < δ → Tendsto x atTop (𝓝 (diseaseFree p))

/-- For admissible parameters and `R₀ > 1`, the disease-free equilibrium is not
Lyapunov stable. Aldila and Angelina (2021), Theorem 1. -/
theorem_wanted diseaseFree_unstable {p : Params} (hp : p.Admissible)
    (hR : 1 < reproductionNumber p) : ¬ IsLyapunovStable p (diseaseFree p)

/-- An endemic equilibrium has positive entries in all four compartments and a vanishing
vector field. Aldila and Angelina (2021), Section 3.2. -/
def IsEndemicEquilibrium (p : Params) (x : State) : Prop := (∀ i, 0 < x i) ∧ field p x = 0

/-- The endemic-equilibrium polynomial of Aldila and Angelina (2021), equation (5),
in factored form. For `H = Λ_h / μ_h`, `M = Λ_v / (μ_v + u₂)`, `m = μ_v + u₂`,
`D = H + (bias - 1) X`, `Q = m D + β_v bias X` and `T = 1 + a X`, it is
`m μ_h² (D Q ((μ_h + δ₀) T + u₁ δ₁) - β_h β_v bias M (H - X) T)`.
The cubic coefficient can vanish, for example if `a = 0` or `bias = 1`. -/
noncomputable def endemicPolynomial (p : Params) : Polynomial ℝ :=
  let X : Polynomial ℝ := Polynomial.X
  let H := Polynomial.C (p.lambdaH / p.muH)
  let D := H + Polynomial.C (p.bias - 1) * X
  let Q := Polynomial.C (vectorRemoval p) * D + Polynomial.C (p.betaV * p.bias) * X
  let T := 1 + Polynomial.C p.a * X
  Polynomial.C (vectorRemoval p * p.muH ^ 2) *
    (D * Q * (Polynomial.C (p.muH + p.delta0) * T + Polynomial.C (p.u1 * p.delta1)) -
      Polynomial.C (p.betaH * p.betaV * p.bias * (p.lambdaV / vectorRemoval p)) * (H - X) * T)

/-- Reconstruct the four coordinates of an endemic equilibrium from its infected-human
coordinate `i`. The two totals are fixed by recruitment and removal; the infected-mosquito
coordinate is determined by its equilibrium balance in equation (1). -/
noncomputable def endemicState (p : Params) (i : ℝ) : State :=
  let H := p.lambdaH / p.muH
  let M := p.lambdaV / vectorRemoval p
  let D := H + (p.bias - 1) * i
  let Iv := p.betaV * p.bias * i * M / (vectorRemoval p * D + p.betaV * p.bias * i)
  ![H - i, i, M - Iv, Iv]

/-- For admissible parameters, endemic equilibria are precisely the reconstructions of
roots of the polynomial in equation (5) of Aldila and Angelina (2021) whose infected-human
coordinate is strictly between zero and the equilibrium human total. The upper endpoint
selects roots with a positive susceptible-human coordinate, not all algebraic roots. -/
theorem_wanted endemicEquilibrium_iff {p : Params} (hp : p.Admissible) {x : State} :
    IsEndemicEquilibrium p x ↔
      0 < x 1 ∧ x 1 < p.lambdaH / p.muH ∧ (endemicPolynomial p).eval (x 1) = 0 ∧
      x = endemicState p (x 1)

/-- For admissible parameters, if `R₀ > 1` then system (1) has an endemic equilibrium.
Aldila and Angelina (2021), Theorem 2. -/
theorem_wanted exists_endemicEquilibrium {p : Params} (hp : p.Admissible)
    (hR : 1 < reproductionNumber p) : ∃ x, IsEndemicEquilibrium p x

/-- Keep all parameters but `β_h` fixed and choose `β_h` so that the nonnegative
reproduction parameter is `r`. This is the reparametrization in Section 3.2 of
Aldila and Angelina (2021). -/
noncomputable def atReproduction (p : Params) (r : ℝ) : Params :=
  { p with betaH := r ^ 2 * p.lambdaH * vectorRemoval p ^ 2 * humanRemoval p /
    (p.muH * p.bias * p.lambdaV * p.betaV) }

/-- Backward bifurcation at `R₀ = 1` in the family obtained by varying `β_h`.
For admissible parameters satisfying the cross-multiplied inequality (6), there is a
local branch of roots of the endemic equilibrium polynomial through `I_h = 0` at
`R₀ = 1`, with strictly negative derivative there. For `R₀` in an interval just below
one there are two distinct endemic equilibria, coexisting with the disease-free equilibrium.
The inequality is written without dividing by `u₁` and equals `a > a*` when `u₁ > 0`.
Aldila and Angelina (2021), Theorems 3–4. -/
theorem_wanted backwardBifurcation {p : Params} (hp : p.Admissible)
    (ha : p.muH * humanRemoval p *
        (p.bias * p.betaV + (2 * p.bias - 1) * vectorRemoval p) <
      p.a * (vectorRemoval p * p.lambdaH * p.delta1 * p.u1)) :
    (∃ (i : ℝ → ℝ) (slope : ℝ), i 1 = 0 ∧ slope < 0 ∧ HasDerivAt i slope 1 ∧
      ∀ᶠ r in 𝓝 (1 : ℝ), (endemicPolynomial (atReproduction p r)).eval (i r) = 0) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ r ∈ Ioo (1 - ε) 1,
      ∃ x y, x ≠ y ∧ IsEndemicEquilibrium (atReproduction p r) x ∧
        IsEndemicEquilibrium (atReproduction p r) y ∧
        ∀ z, IsEndemicEquilibrium (atReproduction p r) z → z = x ∨ z = y

end Domains.Biology.Epidemiology.VectorBiasMalaria
