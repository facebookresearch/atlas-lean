/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

/-!
# Antithetic integral control of ER cholesterol

The controller species are the SREBP/Scap/Insig complex and active cholesterol.
Their rates share one loss term. Subtracting the rates identifies the integral variable;
combining the stationary balances also identifies three other input-independent concentrations.
Neither result asserts that a trajectory converges to an equilibrium.
-/

@[expose] public section

namespace AntitheticERCholesterol

/-- The thirteen mass-action rates, in the order of equations (1)–(13). The state `x` is ordered
as `(Sci, C, Sr, Sh, R, Cf, Cp, Ce, E, HR, H, Sp, P)`; `ldl` is the external input `CL`, not
another dynamical coordinate. The functions `k` and `p` use the paper's one-based rate indices.
`μ, θ, η, α` are the reference, sensing, sequestration and HMG-CoA production rates. These are
polynomial expressions over any commutative ring; evaluation at real concentrations gives the
vector field, with no positivity restriction needed for evaluation.

Sources: R. Scheepers and R. P. Araujo, doi:10.3389/fcell.2023.1244297, §4.2, Eqs. (1)–(13). -/
def massAction {A : Type*} [CommRing A] (k p : ℕ → A) (μ θ η α ldl : A)
    (x : Fin 13 → A) : Fin 13 → A :=
  let sci := x 0; let c := x 1; let sr := x 2; let sh := x 3; let r := x 4
  let cf := x 5; let cp := x 6; let ce := x 7; let e := x 8; let hr := x 9
  let h := x 10; let sp := x 11; let pcsk := x 12
  ![μ - η * sci * c,
    θ * ce - η * sci * c,
    k 1 * sci - k 2 * sr,
    k 1 * sci - k 10 * sh,
    p 1 * sr - k 11 * r - k 14 * pcsk * r,
    k 3 * ldl * r - k 4 * cf,
    k 4 * cf - k 5 * cp + k 6 * ce,
    k 5 * cp - k 6 * ce + k 9 * hr * h - k 12 * ce - k 7 * ce + k 8 * e,
    k 7 * ce - k 8 * e,
    p 2 * sh - k 15 * hr * ce,
    α - k 9 * hr * h,
    k 1 * sci - k 13 * sp,
    p 3 * sp - k 16 * pcsk]

/-- At any real time `t` at which the real concentrations `C` and `Sci` have the two controller
rates `θ Ce − η Sci C` and `μ − η Sci C`, respectively, the derivative of `C − Sci` is `θ Ce − μ`.
Only the value of the ER concentration `ce` at `t` enters; the sequestration rate cancels.

Sources: R. Scheepers and R. P. Araujo, doi:10.3389/fcell.2023.1244297, §4.2,
Eqs. (1), (2), (16). -/
theorem hasDerivAt_controllerDifference {c sci : ℝ → ℝ} {μ θ η ce t : ℝ}
    (hc : HasDerivAt c (θ * ce - η * sci t * c t) t)
    (hsci : HasDerivAt sci (μ - η * sci t * c t) t) :
    HasDerivAt (fun s ↦ c s - sci s) (θ * ce - μ) t :=
  (hc.sub hsci).congr_deriv (by ring)

/-- At any real steady state of all thirteen mass-action equations, for any LDL input, if `θ`,
`k₄`, `k₅` and `k₈` are nonzero, the equilibria of `Ce, E, Cp, Cf` are respectively `μ/θ`,
`k₇ μ/(k₈ θ)`, `((k₆+k₁₂)μ−θα)/(k₅ θ)` and `(k₁₂ μ−θα)/(k₄ θ)`. The expressions do not
involve the input. Positivity and stability are not needed for this equilibrium implication.

Sources: R. Scheepers and R. P. Araujo, doi:10.3389/fcell.2023.1244297, §4.2, after Eq. (15). -/
theorem steadyState_setPoints {k p : ℕ → ℝ} {μ θ η α ldl : ℝ} {x : Fin 13 → ℝ}
    (hθ : θ ≠ 0) (h₄ : k 4 ≠ 0) (h₅ : k 5 ≠ 0) (h₈ : k 8 ≠ 0)
    (hx : massAction k p μ θ η α ldl x = 0) :
    x 7 = μ / θ ∧ x 8 = k 7 * μ / (k 8 * θ) ∧
      x 6 = ((k 6 + k 12) * μ - θ * α) / (k 5 * θ) ∧
      x 5 = (k 12 * μ - θ * α) / (k 4 * θ) := by
  have hs : μ - η * x 0 * x 1 = 0 := congrFun hx 0
  have hc : θ * x 7 - η * x 0 * x 1 = 0 := congrFun hx 1
  have hp : k 4 * x 5 - k 5 * x 6 + k 6 * x 7 = 0 := congrFun hx 6
  have he : k 5 * x 6 - k 6 * x 7 + k 9 * x 9 * x 10 - k 12 * x 7 - k 7 * x 7 +
      k 8 * x 8 = 0 := congrFun hx 7
  have hE : k 7 * x 7 - k 8 * x 8 = 0 := congrFun hx 8
  have hH : α - k 9 * x 9 * x 10 = 0 := congrFun hx 10
  have hset : θ * x 7 = μ := by linear_combination hc - hs
  refine ⟨(eq_div_iff hθ).2 ?_, (eq_div_iff (mul_ne_zero h₈ hθ)).2 ?_,
    (eq_div_iff (mul_ne_zero h₅ hθ)).2 ?_, (eq_div_iff (mul_ne_zero h₄ hθ)).2 ?_⟩
  · linear_combination hset
  · linear_combination k 7 * hset - θ * hE
  · linear_combination θ * (he + hE + hH) + (k 6 + k 12) * hset
  · linear_combination θ * (hp + he + hE + hH) + k 12 * hset

end AntitheticERCholesterol
