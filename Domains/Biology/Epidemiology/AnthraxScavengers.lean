/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Data.Fin.VecNotation

/-!
# Zebra–carcass–scavenger anthrax model

Mackey and Kribs (2021) model living zebras `z`, carcasses `u` of zebras that died naturally,
anthrax carcasses `c` and obligate scavengers `j`, with positive parameters
`r, K, μ, a, ρ, α, b, d`:

  `z' = r z (1 - z / K) - μ z - a c z`,
  `u' = μ z - ρ u - α j u`,
  `c' = a c z - ρ c - α j c`,
  `j' = b j (u + c) - d j`.

Zebras grow logistically and die naturally or after contact with anthrax carcasses, carcasses
decompose or are eaten by scavengers, and scavengers reproduce on carcasses of either kind.

## Main definitions

* `State`, `Params`, `Params.Positive`: the state space `ℝ⁴` in the coordinates `(z, u, c, j)`,
  the eight parameters, and the standing assumption that they are all positive.
* `field`: the right-hand side of the model.
* `m`, `RZ`, `RJ`, `DE1`, `DE3`: the zebra death-to-birth ratio `m = μ / r`, the anthrax
  reproduction numbers without and with scavengers, and the scavenger demographic reproduction
  numbers without and with anthrax.
* `E1`, `E2`, `E3`, `E4`: the equilibria other than the extinction state `0`.
* `IsLocallyAsymptoticallyStable`: Lyapunov stability of a state for the forward solutions of the
  model, together with convergence to it of every forward solution that starts close enough.

## References

* C. Mackey and C. Kribs, "Can scavengers save zebras from anthrax? A modeling study",
  Infectious Disease Modelling 6 (2021) 56–74, Section 2, Eqs. (1)–(4), Section 3.1,
  Eqs. (5)–(8), Section 3.2, Section 3.3, Tables 2 and 3, and Section 4,
  <https://doi.org/10.1016/j.idm.2020.10.016>.
-/

@[expose] public section

open Filter Topology MathlibExt.Analysis.ODE

namespace Domains.Biology.Epidemiology.AnthraxScavengers

/-- **State of the anthrax–scavenger model.** The coordinates `(z, u, c, j)` are the living
zebras, the carcasses of zebras that died naturally, the anthrax carcasses and the scavengers.
`Fin 4 → ℝ` carries the sup norm. -/
abbrev State := Fin 4 → ℝ

/-- **Parameters of the anthrax–scavenger model.** The zebra intrinsic growth rate `r`, carrying
capacity `K` and natural death rate `μ`, the rate `a` at which zebras contract anthrax from
anthrax carcasses, the decomposition rate `ρ` of carcasses, the rate `α` at which scavengers eat
carcasses, and the birth rate `b` and death rate `d` of scavengers.

Source: Mackey and Kribs (2021), Section 2, Table 1. -/
structure Params where
  /-- Intrinsic growth rate of zebras. -/
  r : ℝ
  /-- Carrying capacity of zebras. -/
  K : ℝ
  /-- Natural death rate of zebras. -/
  μ : ℝ
  /-- Rate of contact of zebras with anthrax carcasses. -/
  a : ℝ
  /-- Decomposition rate of carcasses. -/
  ρ : ℝ
  /-- Rate at which scavengers eat carcasses. -/
  α : ℝ
  /-- Birth rate of scavengers. -/
  b : ℝ
  /-- Death rate of scavengers. -/
  d : ℝ

namespace Params

/-- **Positive parameters.** All eight parameters `r, K, μ, a, ρ, α, b, d` are positive.

Source: Mackey and Kribs (2021), Section 2. -/
structure Positive (P : Params) : Prop where
  r_pos : 0 < P.r
  K_pos : 0 < P.K
  μ_pos : 0 < P.μ
  a_pos : 0 < P.a
  ρ_pos : 0 < P.ρ
  α_pos : 0 < P.α
  b_pos : 0 < P.b
  d_pos : 0 < P.d

end Params

/-- **Vector field of the anthrax–scavenger model.** At `x = (z, u, c, j)` it is
`(r z (1 - z / K) - μ z - a c z, μ z - ρ u - α j u, a c z - ρ c - α j c, b j (u + c) - d j)`.

Source: Mackey and Kribs (2021), Section 2, Eqs. (1)–(4). -/
noncomputable def field (P : Params) (x : State) : State :=
  ![P.r * x 0 * (1 - x 0 / P.K) - P.μ * x 0 - P.a * x 2 * x 0,
    P.μ * x 0 - P.ρ * x 1 - P.α * x 3 * x 1,
    P.a * x 2 * x 0 - P.ρ * x 2 - P.α * x 3 * x 2,
    P.b * x 3 * (x 1 + x 2) - P.d * x 3]

/-- **Zebra death-to-birth ratio.** `m = μ / r`.

Source: Mackey and Kribs (2021), Section 3.2. -/
noncomputable def m (P : Params) : ℝ :=
  P.μ / P.r

/-- **Anthrax reproduction number without scavengers.** `R_Z = a K (1 - m) / ρ`.

Source: Mackey and Kribs (2021), Section 3.2. -/
noncomputable def RZ (P : Params) : ℝ :=
  P.a * P.K * (1 - m P) / P.ρ

/-- **Anthrax reproduction number with scavengers.** `R_J = a d / (b μ)`.

Source: Mackey and Kribs (2021), Section 3.2. -/
noncomputable def RJ (P : Params) : ℝ :=
  P.a * P.d / (P.b * P.μ)

/-- **Scavenger demographic reproduction number without anthrax.**
`D(E₁) = b μ K (1 - m) / (ρ d)`.

Source: Mackey and Kribs (2021), Section 4. -/
noncomputable def DE1 (P : Params) : ℝ :=
  P.b * P.μ * P.K * (1 - m P) / (P.ρ * P.d)

/-- **Scavenger demographic reproduction number with anthrax.**
`D(E₃) = (b r / (a d)) (1 - ρ / (a K))`.

Source: Mackey and Kribs (2021), Section 4. -/
noncomputable def DE3 (P : Params) : ℝ :=
  P.b * P.r / (P.a * P.d) * (1 - P.ρ / (P.a * P.K))

/-- **Equilibrium without anthrax and without scavengers.**
`E₁ = (K (1 - m), (μ / ρ) K (1 - m), 0, 0)`.

Source: Mackey and Kribs (2021), Section 3.1, Eq. (5). -/
noncomputable def E1 (P : Params) : State :=
  ![P.K * (1 - m P), P.μ / P.ρ * (P.K * (1 - m P)), 0, 0]

/-- **Equilibrium with scavengers and without anthrax.**
`E₂ = (K (1 - m), d / b, 0, (1 / α) ((b μ / d) K (1 - m) - ρ))`.

Source: Mackey and Kribs (2021), Section 3.1, Eq. (6). -/
noncomputable def E2 (P : Params) : State :=
  ![P.K * (1 - m P), P.d / P.b, 0, (P.b * P.μ / P.d * (P.K * (1 - m P)) - P.ρ) / P.α]

/-- **Equilibrium with anthrax and without scavengers.**
`E₃ = (ρ / a, μ / a, (r / (a K)) (K (1 - m) - ρ / a), 0)`.

Source: Mackey and Kribs (2021), Section 3.1, Eq. (7). -/
noncomputable def E3 (P : Params) : State :=
  ![P.ρ / P.a, P.μ / P.a, P.r / (P.a * P.K) * (P.K * (1 - m P) - P.ρ / P.a), 0]

/-- **Equilibrium with anthrax and with scavengers.**
`E₄ = (K (1 - a d / (b r)), μ / a, d / b - μ / a, (a / α) K (1 - a d / (b r)) - ρ / α)`.

Source: Mackey and Kribs (2021), Section 3.1, Eq. (8). -/
noncomputable def E4 (P : Params) : State :=
  ![P.K * (1 - P.a * P.d / (P.b * P.r)), P.μ / P.a, P.d / P.b - P.μ / P.a,
    P.a / P.α * (P.K * (1 - P.a * P.d / (P.b * P.r))) - P.ρ / P.α]

/-- **Local asymptotic stability for the anthrax–scavenger model.** `xs` is Lyapunov stable for
the forward solutions of `x' = field P x` (`MathlibExt.Analysis.ODE.IsLyapunovStable`), and
there is `δ > 0` such that every forward solution `x` (`IsForwardSolution`) with
`‖x 0 - xs‖ < δ` tends to `xs` as `t → ∞`. Distances are in the sup norm of `ℝ⁴`, and nearby
initial states need not be nonnegative.

Like `IsLyapunovStable`, the condition concerns forward solutions, which are defined for all
`t ≥ 0`; it does not assert that they exist.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.1, Definition 4.1
(p. 112), with the equilibrium shifted from the origin to `xs`; Mackey and Kribs (2021),
Section 3.3, read it off the eigenvalues of the Jacobian. -/
def IsLocallyAsymptoticallyStable (P : Params) (xs : State) : Prop :=
  IsLyapunovStable (field P) xs ∧
    ∃ δ > 0, ∀ x : ℝ → State, IsForwardSolution (field P) x → ‖x 0 - xs‖ < δ →
      Tendsto x atTop (𝓝 xs)

end Domains.Biology.Epidemiology.AnthraxScavengers
