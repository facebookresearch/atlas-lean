/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.ScalarLinearNonnegativity
import MathlibExt.Analysis.ODE.ThresholdBarrier
import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A susceptible–infected prey–predator model with dual fear and prey aggregation

Susceptible prey `S`, infected prey `I` and predators `P` follow

  `S' = b₀ S / (1 + k₁ P) · (1 - (S + I) / K) - a₀ S - d₀ Sʳ P - e₀ S I / (1 + k₂ P)`,
  `I' = -a₁ I + e₀ S I / (1 + k₂ P) - d₁ I P`,
  `P' = -a₂ P + d₂ Sʳ P + d₃ I P`

(`Params`, `Params.fieldAt`, `Params.field`, `Params.IsSolution`): logistic growth of the
susceptible prey, whose reproduction is reduced by fear of predators (`k₁`), transmission of the
infection, reduced by fear (`k₂`), predation on aggregated susceptible prey (`Sʳ`, `0 < r < 1`)
and on infected prey, and conversion of the prey into predators. The aggregation term `Sʳ` is not
differentiable at `S = 0`, and the vector field is defined for all real `S` with `Sʳ` read as `0`
for `S < 0`.

* Solutions with nonnegative initial densities stay nonnegative (`Params.IsSolution.nonneg`).
* If `d₂ ≤ d₀` and `d₃ ≤ d₁`, such solutions are uniformly bounded: the total density
  `S + I + P` stays below the larger of its initial value and `M = b₀ K / (4 min (a₀, a₁, a₂))`,
  and is eventually below `M + ε` for every `ε > 0` (`Params.IsSolution.sum_le`).
* If `b₀ > a₀`, the susceptible-only state `E₁ = (S₁, 0, 0)` with `S₁ = K (1 - a₀ / b₀) > 0` is an
  equilibrium, and it is locally exponentially stable when `a₁ > e₀ S₁` and `a₂ > d₂ S₁ʳ`
  (`Params.susceptibleOnly`).
* Every equilibrium with `S > 0` and `P ≥ 0`, among them the predator-free, infection-free and
  coexistence equilibria, is locally exponentially stable when the characteristic polynomial
  `λ³ + Ψ₁ λ² + Ψ₂ λ + Ψ₃` of the Jacobian matrix there satisfies the Routh–Hurwitz conditions
  `Ψ₁ > 0`, `Ψ₃ > 0`, `Ψ₁ Ψ₂ > Ψ₃` (`Params.stable_of_routhHurwitz`).
* At the extinction state `E₀ = (0, 0, 0)` the vector field is not `C¹`, as `Sʳ` is not
  differentiable at `S = 0` (`Params.not_contDiffAt_extinction`).

## Main definitions

* `Params`: the positive parameters, with `0 < r < 1`.
* `Params.fieldAt`, `Params.field`: the vector field, at given fear levels `k₁, k₂` and at those
  of the parameters.
* `Params.IsSolution`: solutions on `[0, ∞)`.
* `Params.jacobianAt`, `Params.jacobian`: the source's Jacobian matrix.

## Main results

* `Params.IsSolution.nonneg`: **nonnegativity** of solutions with nonnegative initial densities.
* `Params.IsSolution.sum_le`: **uniform boundedness** for `d₂ ≤ d₀` and `d₃ ≤ d₁`.
* `Params.susceptibleOnly`: **existence and local stability of `E₁`**.
* `Params.stable_of_routhHurwitz`: **local stability under the Routh–Hurwitz conditions**.
* `Params.not_contDiffAt_extinction`: **the vector field is not `C¹` at `E₀`**.

## Implementation notes

States are vectors `x : Fin 3 → ℝ` with `x 0 = S`, `x 1 = I` and `x 2 = P`, with the sup norm.
Nonnegativity: each component solves a scalar linear equation `u' = g(t) u + h(t)` with `g`
continuous once `P ≥ 0` is known, and `h = 0` except for the loss `-d₀ Sʳ P` in the `S` equation,
which vanishes where `S ≤ 0`; this is
`MathlibExt.Analysis.ODE.ScalarLinearNonnegativity.nonneg_of_hasDerivAt_eq_mul_add`, applied to
`P`, then `I`, then `S`. The `S` equation is not of the form `S' = g(t) S` with `g` bounded near
`S = 0`, and `S` can reach `0` in finite time. Boundedness: along a solution with nonnegative
densities, `(S + I + P)' ≤ b₀ K / 4 - min (a₀, a₁, a₂) (S + I + P)`, as
`b₀ S / (1 + k₁ P) · (1 - (S + I) / K) ≤ b₀ S (1 - S / K)⁺ ≤ b₀ K / 4`; then
`MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici` and
`MathlibExt.Analysis.ODE.BarrierDissipation.eventually_le_of_deriv_le`. Stability: at a state
with `S > 0` and `1 + k₁ P, 1 + k₂ P ≠ 0` the vector field is `C¹` with derivative the source's
Jacobian matrix (`hasFDerivAt_fieldAt`, `contDiffAt_fieldAt`), so Lyapunov's indirect method
`MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt` applies; at
`E₁` the Jacobian
matrix is upper triangular with diagonal `a₀ - b₀`, `e₀ S₁ - a₁`, `d₂ S₁ʳ - a₂`
(`Matrix.IsUpperTriangular.isHurwitz_iff`), and in general the Routh–Hurwitz test is
`Matrix.isHurwitz_iff_charpoly_coeff_fin_three`. The stability conclusions are
`MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable`, which gives Lyapunov stability and
exponential attraction of the solutions starting near the equilibrium, together with the
existence of a solution from every state near it. At `E₀`: every neighbourhood of `E₀` contains a
state `(0, 0, P)` with `P > 0`, where the `S` component of the field is not differentiable in `S`.

Supporting public lemmas: `IsSolution.hasDerivAt_apply`, `IsSolution.deriv_sum_le` (for
`d₂ ≤ d₀`, `d₃ ≤ d₁` and nonnegative initial densities,
`(S + I + P)' ≤ b₀ K / 4 - min (a₀, a₁, a₂) (S + I + P)` along the solution),
`max_rpow_eventuallyEq` (near a state with `S > 0`, `max (S, 0)ʳ = Sʳ`), `hasFDerivAt_fieldAt`,
`contDiffAt_fieldAt` and `stable_of_isHurwitz` (an equilibrium with `S > 0`, `P ≥ 0` and a
Hurwitz Jacobian matrix is locally exponentially stable, with solutions near it).

## References

* K. Antwi-Fordjour, S. P. Westmoreland and K. H. Bearden, *Dual fear phenomenon in an
  eco-epidemiological model with prey aggregation*, Eur. Phys. J. Plus 139 (2024) 518,
  <https://doi.org/10.1140/epjp/s13360-024-05324-7>; numbering as in arXiv:2308.06772: model (1)
  (Section 2), Theorems 3.1, 3.2, 4.1–4.4 and Remark 4.1.
-/

@[expose] public section

open Filter Topology Set

namespace Domains.Biology.Ecology.DualFearSIP

/-- **Parameters of the dual-fear SIP model.** The birth rate `b₀` and carrying capacity `K` of
the prey, the death rates `a₀, a₁, a₂` of susceptible prey, infected prey and predators, the
transmission rate `e₀`, the attack rates `d₀, d₁` of the predators on susceptible and infected
prey, the conversion efficiencies `d₂, d₃`, the aggregation exponent `r`, and the fear levels
`k₁` (reducing prey reproduction) and `k₂` (reducing transmission); all positive, with `r < 1`.

Source: K. Antwi-Fordjour, S. P. Westmoreland and K. H. Bearden, "Dual fear phenomenon in an
eco-epidemiological model with prey aggregation", Eur. Phys. J. Plus 139 (2024) 518,
arXiv:2308.06772, Section 2, model (1) and Table 1. -/
structure Params where
  /-- Birth rate of the prey. -/
  b₀ : ℝ
  /-- Carrying capacity of the prey. -/
  K : ℝ
  /-- Death rate of susceptible prey. -/
  a₀ : ℝ
  /-- Death rate of infected prey. -/
  a₁ : ℝ
  /-- Death rate of predators. -/
  a₂ : ℝ
  /-- Transmission rate. -/
  e₀ : ℝ
  /-- Attack rate on susceptible prey. -/
  d₀ : ℝ
  /-- Attack rate on infected prey. -/
  d₁ : ℝ
  /-- Conversion efficiency of susceptible prey into predators. -/
  d₂ : ℝ
  /-- Conversion efficiency of infected prey into predators. -/
  d₃ : ℝ
  /-- Aggregation exponent. -/
  r : ℝ
  /-- Fear level reducing prey reproduction. -/
  k₁ : ℝ
  /-- Fear level reducing transmission. -/
  k₂ : ℝ
  /-- The birth rate is positive. -/
  b₀_pos : 0 < b₀
  /-- The carrying capacity is positive. -/
  K_pos : 0 < K
  /-- The death rate of susceptible prey is positive. -/
  a₀_pos : 0 < a₀
  /-- The death rate of infected prey is positive. -/
  a₁_pos : 0 < a₁
  /-- The death rate of predators is positive. -/
  a₂_pos : 0 < a₂
  /-- The transmission rate is positive. -/
  e₀_pos : 0 < e₀
  /-- The attack rate on susceptible prey is positive. -/
  d₀_pos : 0 < d₀
  /-- The attack rate on infected prey is positive. -/
  d₁_pos : 0 < d₁
  /-- The conversion efficiency of susceptible prey is positive. -/
  d₂_pos : 0 < d₂
  /-- The conversion efficiency of infected prey is positive. -/
  d₃_pos : 0 < d₃
  /-- The aggregation exponent is positive. -/
  r_pos : 0 < r
  /-- The aggregation exponent is less than one. -/
  r_lt_one : r < 1
  /-- The fear level reducing reproduction is positive. -/
  k₁_pos : 0 < k₁
  /-- The fear level reducing transmission is positive. -/
  k₂_pos : 0 < k₂

namespace Params

variable (p : Params)

/-- **Vector field of the dual-fear SIP model at given fear levels.** At fear levels `k₁, k₂` and
state `(S, I, P)`, the vector with components
`b₀ S / (1 + k₁ P) · (1 - (S + I) / K) - a₀ S - d₀ Sʳ P - e₀ S I / (1 + k₂ P)`,
`-a₁ I + e₀ S I / (1 + k₂ P) - d₁ I P` and `-a₂ P + d₂ Sʳ P + d₃ I P`, for all real `S, I, P`,
with `Sʳ` read as `0` for `S < 0` and a quotient by `0` read as `0`.

The source's version: the right-hand side `(G₁, G₂, G₃)` of model (1), at densities
`S, I, P ≥ 0`, with the fear levels of the parameters.

Source: Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772, Section 2,
model (1). -/
noncomputable def fieldAt (k₁ k₂ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p.b₀ * x 0 / (1 + k₁ * x 2) * (1 - (x 0 + x 1) / p.K) - p.a₀ * x 0 -
      p.d₀ * max (x 0) 0 ^ p.r * x 2 - p.e₀ * x 0 * x 1 / (1 + k₂ * x 2),
    -(p.a₁ * x 1) + p.e₀ * x 0 * x 1 / (1 + k₂ * x 2) - p.d₁ * x 1 * x 2,
    -(p.a₂ * x 2) + p.d₂ * max (x 0) 0 ^ p.r * x 2 + p.d₃ * x 1 * x 2]

/-- **Vector field of the dual-fear SIP model.** `fieldAt` at the fear levels `k₁, k₂` of the
parameters.

The source's version: the right-hand side `(G₁, G₂, G₃)` of model (1), at densities
`S, I, P ≥ 0`.

Source: Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772, Section 2,
model (1). -/
noncomputable def field : (Fin 3 → ℝ) → Fin 3 → ℝ := p.fieldAt p.k₁ p.k₂

/-- **Solution of the dual-fear SIP model.** `z` solves the model on `[0, ∞)`: `z'(t) = field (z t)`
for every `t ≥ 0`, the derivative at `t = 0` being two-sided, from any initial state `z(0)`.

The source's version: the solutions `(S(t), I(t), P(t))` of model (1) for `t ≥ 0`, from
nonnegative initial densities.

Source: Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772, model (1) and
Theorem 3.1. -/
def IsSolution (z : ℝ → Fin 3 → ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → HasDerivAt z (p.field (z t)) t

/-- **Jacobian matrix of the dual-fear SIP model at given fear levels.** At fear levels `k₁, k₂`
and state `(S, I, P)`, the matrix `J` with entries
`J₁₁ = b₀ (K - 2 S - I) / (K (1 + k₁ P)) - a₀ - r d₀ S^(r - 1) P - e₀ I / (1 + k₂ P)`,
`J₁₂ = -b₀ S / (K (1 + k₁ P)) - e₀ S / (1 + k₂ P)`,
`J₁₃ = k₁ b₀ S (S + I - K) / (K (1 + k₁ P)²) - d₀ Sʳ + k₂ e₀ S I / (1 + k₂ P)²`,
`J₂₁ = e₀ I / (1 + k₂ P)`, `J₂₂ = e₀ S / (1 + k₂ P) - a₁ - d₁ P`,
`J₂₃ = -k₂ e₀ S I / (1 + k₂ P)² - d₁ I`, `J₃₁ = r d₂ S^(r - 1) P`, `J₃₂ = d₃ P` and
`J₃₃ = -a₂ + d₂ Sʳ + d₃ I`, for all real `S, I, P`, with `Sʳ` and `S^(r - 1)` read as `0` for
`S ≤ 0` and a quotient by `0` read as `0`.

The source's version: the Jacobian matrix of model (1) of Section 4.2, at the fear levels of the
parameters and densities with `S > 0`.

Source: Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772, Section 4.2. -/
noncomputable def jacobianAt (k₁ k₂ : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p.b₀ * (p.K - 2 * x 0 - x 1) / (p.K * (1 + k₁ * x 2)) - p.a₀ -
      p.r * p.d₀ * max (x 0) 0 ^ (p.r - 1) * x 2 - p.e₀ * x 1 / (1 + k₂ * x 2),
    -(p.b₀ * x 0 / (p.K * (1 + k₁ * x 2))) - p.e₀ * x 0 / (1 + k₂ * x 2),
    k₁ * p.b₀ * x 0 * (x 0 + x 1 - p.K) / (p.K * (1 + k₁ * x 2) ^ 2) - p.d₀ * max (x 0) 0 ^ p.r +
      k₂ * p.e₀ * x 0 * x 1 / (1 + k₂ * x 2) ^ 2;
    p.e₀ * x 1 / (1 + k₂ * x 2), p.e₀ * x 0 / (1 + k₂ * x 2) - p.a₁ - p.d₁ * x 2,
    -(k₂ * p.e₀ * x 0 * x 1 / (1 + k₂ * x 2) ^ 2) - p.d₁ * x 1;
    p.r * p.d₂ * max (x 0) 0 ^ (p.r - 1) * x 2, p.d₃ * x 2,
    -p.a₂ + p.d₂ * max (x 0) 0 ^ p.r + p.d₃ * x 1]

/-- **Jacobian matrix of the dual-fear SIP model.** `jacobianAt` at the fear levels `k₁, k₂` of
the parameters.

The source's version: the Jacobian matrix of model (1) of Section 4.2, at densities with
`S > 0`.

Source: Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772, Section 4.2. -/
noncomputable def jacobian : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := p.jacobianAt p.k₁ p.k₂

/-! ### Nonnegativity and boundedness -/

section Solution

variable {p} {z : ℝ → Fin 3 → ℝ}

-- Along a solution, each density has the derivative given by its component of the field at every
-- `t ≥ 0`.
theorem IsSolution.hasDerivAt_apply (hz : p.IsSolution z) (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => z s i) (p.field (z t) i) t :=
  hasDerivAt_pi.1 (hz t ht) i

/-- **Nonnegativity of solutions of the dual-fear SIP model.** Every solution `(S, I, P)` on
`[0, ∞)` with `S(0), I(0), P(0) ≥ 0` has `S(t), I(t), P(t) ≥ 0` for every `t ≥ 0`.

The source's version: the solutions of model (1) are nonnegative for all `t ≥ 0`.

Source: Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772, Theorem 3.1; the
proof, by uniqueness for the scalar linear equations solved by the three densities, is derived
here. -/
theorem IsSolution.nonneg (hz : p.IsSolution z) (h0 : ∀ i, 0 ≤ z 0 i) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 3) : 0 ≤ z t i := by
  have hc : ∀ i : Fin 3, ContinuousOn (fun s => z s i) (Ici 0) := fun i s hs =>
    (hz.hasDerivAt_apply i hs).continuousAt.continuousWithinAt
  have hmax : ContinuousOn (fun s => max (z s 0) 0) (Ici 0) :=
    Continuous.comp_continuousOn (g := fun u : ℝ => max u 0) (by fun_prop) (hc 0)
  have hrc : ContinuousOn (fun s => max (z s 0) 0 ^ p.r) (Ici 0) :=
    hmax.rpow_const fun _ _ => Or.inr p.r_pos.le
  -- the predator density
  have hP : ∀ s, 0 ≤ s → 0 ≤ z s 2 := fun s hs =>
    MathlibExt.Analysis.ODE.ScalarLinearNonnegativity.nonneg_of_hasDerivAt_eq_mul_add
      (h := fun _ => 0) (g := fun s => -p.a₂ + p.d₂ * max (z s 0) 0 ^ p.r + p.d₃ * z s 1)
      (fun s hs => by
        convert hz.hasDerivAt_apply 2 hs using 1
        simp [field, fieldAt]
        ring)
      ((continuousOn_const.add (continuousOn_const.mul hrc)).add (continuousOn_const.mul (hc 1)))
      (fun _ _ _ => rfl) (h0 2) hs
  -- the infected prey density
  have hI : ∀ s, 0 ≤ s → 0 ≤ z s 1 := fun s hs =>
    MathlibExt.Analysis.ODE.ScalarLinearNonnegativity.nonneg_of_hasDerivAt_eq_mul_add
      (h := fun _ => 0) (g := fun s => -p.a₁ + p.e₀ * z s 0 / (1 + p.k₂ * z s 2) - p.d₁ * z s 2)
      (fun s hs => by
        convert hz.hasDerivAt_apply 1 hs using 1
        simp [field, fieldAt]
        ring)
      ((continuousOn_const.add ((continuousOn_const.mul (hc 0)).div
        (continuousOn_const.add (continuousOn_const.mul (hc 2))) fun s hs =>
          (show 0 < 1 + p.k₂ * z s 2 by nlinarith [mul_nonneg p.k₂_pos.le (hP s hs)]).ne')).sub
        (continuousOn_const.mul (hc 2)))
      (fun _ _ _ => rfl) (h0 1) hs
  -- the susceptible prey density
  have hS : ∀ s, 0 ≤ s → 0 ≤ z s 0 := fun s hs =>
    MathlibExt.Analysis.ODE.ScalarLinearNonnegativity.nonneg_of_hasDerivAt_eq_mul_add
      (h := fun s => -(p.d₀ * max (z s 0) 0 ^ p.r * z s 2))
      (g := fun s => p.b₀ / (1 + p.k₁ * z s 2) * (1 - (z s 0 + z s 1) / p.K) - p.a₀ -
        p.e₀ * z s 1 / (1 + p.k₂ * z s 2))
      (fun s hs => by
        convert hz.hasDerivAt_apply 0 hs using 1
        simp [field, fieldAt]
        ring)
      ((((continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul (hc 2)))
        fun s hs =>
          (show 0 < 1 + p.k₁ * z s 2 by nlinarith [mul_nonneg p.k₁_pos.le (hP s hs)]).ne').mul
        (continuousOn_const.sub (((hc 0).add (hc 1)).div_const _))).sub continuousOn_const).sub
        ((continuousOn_const.mul (hc 1)).div
        (continuousOn_const.add (continuousOn_const.mul (hc 2))) fun s hs =>
          (show 0 < 1 + p.k₂ * z s 2 by nlinarith [mul_nonneg p.k₂_pos.le (hP s hs)]).ne'))
      (fun s _ hle => by simp [max_eq_right hle, Real.zero_rpow p.r_pos.ne']) (h0 0) hs
  fin_cases i
  · exact hS t ht
  · exact hI t ht
  · exact hP t ht

-- Along a solution with nonnegative densities and `d₂ ≤ d₀`, `d₃ ≤ d₁`, the total density
-- `Q = S + I + P` satisfies `Q' ≤ b₀ K / 4 - min (a₀, a₁, a₂) Q`.
theorem IsSolution.deriv_sum_le (h₂ : p.d₂ ≤ p.d₀) (h₃ : p.d₃ ≤ p.d₁) (hz : p.IsSolution z)
    (h0 : ∀ i, 0 ≤ z 0 i) {t : ℝ} (ht : 0 ≤ t) :
    p.field (z t) 0 + p.field (z t) 1 + p.field (z t) 2 ≤
      p.b₀ * p.K / 4 - min p.a₀ (min p.a₁ p.a₂) * (z t 0 + z t 1 + z t 2) := by
  have hS := hz.nonneg h0 ht 0
  have hI := hz.nonneg h0 ht 1
  have hP := hz.nonneg h0 ht 2
  set S := z t 0
  set I := z t 1
  set P := z t 2
  have hb := p.b₀_pos
  have hK := p.K_pos
  have hD₁ : 1 ≤ 1 + p.k₁ * P := by have := p.k₁_pos; nlinarith
  have hm : 0 ≤ max S 0 ^ p.r := Real.rpow_nonneg (le_max_right _ _) _
  -- the logistic term is at most `b₀ K / 4`
  have hlog : p.b₀ * S / (1 + p.k₁ * P) * (1 - (S + I) / p.K) ≤ p.b₀ * p.K / 4 := by
    rcases le_or_gt (1 - (S + I) / p.K) 0 with hu | hu
    · have : 0 ≤ p.b₀ * S / (1 + p.k₁ * P) := by positivity
      nlinarith [mul_nonpos_of_nonneg_of_nonpos this hu]
    · have h1 : p.b₀ * S / (1 + p.k₁ * P) * (1 - (S + I) / p.K) ≤
          p.b₀ * S * (1 - (S + I) / p.K) := by
        have hbS : 0 ≤ p.b₀ * S := by positivity
        have : p.b₀ * S / (1 + p.k₁ * P) ≤ p.b₀ * S := div_le_self hbS hD₁
        exact mul_le_mul_of_nonneg_right this hu.le
      have h2 : p.b₀ * S * (1 - (S + I) / p.K) ≤ p.b₀ * p.K / 4 := by
        have hIK : 0 ≤ I / p.K := by positivity
        have hsq : S * (1 - S / p.K) ≤ p.K / 4 := by
          rw [mul_sub, mul_one, ← sub_nonneg]
          have : p.K / 4 - (S - S * (S / p.K)) = (S - p.K / 2) ^ 2 / p.K := by
            field_simp
            ring
          rw [this]
          positivity
        have : S * (1 - (S + I) / p.K) ≤ S * (1 - S / p.K) := by
          apply mul_le_mul_of_nonneg_left _ hS
          rw [add_div]
          linarith
        nlinarith
      linarith
  have hξ₀ : min p.a₀ (min p.a₁ p.a₂) ≤ p.a₀ := min_le_left _ _
  have hξ₁ : min p.a₀ (min p.a₁ p.a₂) ≤ p.a₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hξ₂ : min p.a₀ (min p.a₁ p.a₂) ≤ p.a₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hsum : p.field (z t) 0 + p.field (z t) 1 + p.field (z t) 2 =
      p.b₀ * S / (1 + p.k₁ * P) * (1 - (S + I) / p.K) - p.a₀ * S - p.a₁ * I - p.a₂ * P -
        (p.d₀ - p.d₂) * max S 0 ^ p.r * P - (p.d₁ - p.d₃) * I * P := by
    simp [field, fieldAt, S, I, P]
    ring
  rw [hsum]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h₂) hm) hP,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h₃) hI) hP, mul_le_mul_of_nonneg_right hξ₀ hS,
    mul_le_mul_of_nonneg_right hξ₁ hI, mul_le_mul_of_nonneg_right hξ₂ hP]

/-- **Uniform boundedness of solutions of the dual-fear SIP model.** Let `d₂ ≤ d₀`, `d₃ ≤ d₁`
and `M = b₀ K / (4 min (a₀, a₁, a₂))`. Every solution `(S, I, P)` on `[0, ∞)` with
`S(0), I(0), P(0) ≥ 0` satisfies `S(t) + I(t) + P(t) ≤ max (S(0) + I(0) + P(0), M)` for every
`t ≥ 0`, and for every `ε > 0`, `S(t) + I(t) + P(t) ≤ M + ε` for all large `t`.

The source's version: for `d₂ < d₀` and `d₃ < d₁`, the solutions with positive initial densities
are uniformly bounded, with `lim sup (S + I + P) ≤ W / ξ` for constants `W, ξ > 0`.

The proof of Theorem 3.2 replaces `b₀ S / (1 + k₁ P) · (1 - (S + I) / K)` by `b₀ S (1 - S / K)`,
which fails at the states with `S > K`, `I = 0` and `P > 0`.

Source: Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772, Theorem 3.2; the
bound `b₀ S / (1 + k₁ P) · (1 - (S + I) / K) ≤ b₀ K / 4`, which holds also when `S + I > K`,
and the constant `M` are derived here. -/
theorem IsSolution.sum_le (h₂ : p.d₂ ≤ p.d₀) (h₃ : p.d₃ ≤ p.d₁) (hz : p.IsSolution z)
    (h0 : ∀ i, 0 ≤ z 0 i) :
    (∀ t, 0 ≤ t → z t 0 + z t 1 + z t 2 ≤
      max (z 0 0 + z 0 1 + z 0 2) (p.b₀ * p.K / (4 * min p.a₀ (min p.a₁ p.a₂)))) ∧
    ∀ ε > 0, ∀ᶠ t in atTop,
      z t 0 + z t 1 + z t 2 ≤ p.b₀ * p.K / (4 * min p.a₀ (min p.a₁ p.a₂)) + ε := by
  set ξ := min p.a₀ (min p.a₁ p.a₂) with hξ
  have hξpos : 0 < ξ := lt_min p.a₀_pos (lt_min p.a₁_pos p.a₂_pos)
  set M := p.b₀ * p.K / (4 * ξ) with hM
  have hξM : ξ * M = p.b₀ * p.K / 4 := by
    rw [hM]
    field_simp
  have hQ : ∀ s, 0 ≤ s → HasDerivAt (fun s => z s 0 + z s 1 + z s 2)
      (p.field (z s) 0 + p.field (z s) 1 + p.field (z s) 2) s := fun s hs =>
    ((hz.hasDerivAt_apply 0 hs).add (hz.hasDerivAt_apply 1 hs)).add (hz.hasDerivAt_apply 2 hs)
  refine ⟨fun t ht => ?_, fun ε hε => ?_⟩
  · refine MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := -ξ) hQ
      (le_max_left _ _) (fun s hs hlt _ => ?_) t ht
    have hd := hz.deriv_sum_le h₂ h₃ h0 hs
    have hMc : M ≤ max (z 0 0 + z 0 1 + z 0 2) M := le_max_right _ _
    nlinarith
  · refine MathlibExt.Analysis.ODE.BarrierDissipation.eventually_le_of_deriv_le (t₀ := 0)
      (c := ξ * ε) (by positivity) (fun s hs => hQ s hs.le) fun s hs hle => ?_
    have hd := hz.deriv_sum_le h₂ h₃ h0 hs.le
    nlinarith

end Solution

/-! ### Linearization at states with positive susceptible density -/

-- Near a state with `S > 0`, the aggregation term `max (S, 0)ʳ` equals `Sʳ`.
theorem max_rpow_eventuallyEq {x : Fin 3 → ℝ} (hx : 0 < x 0) :
    (fun y : Fin 3 → ℝ => max (y 0) 0 ^ p.r) =ᶠ[𝓝 x] fun y => y 0 ^ p.r := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds hx)] with y hy
  rw [max_eq_left hy.le]

-- At a state with `S > 0` and `1 + k₁ P, 1 + k₂ P ≠ 0`, the vector field at fear levels `k₁, k₂`
-- has derivative `jacobianAt k₁ k₂`.
theorem hasFDerivAt_fieldAt {k₁ k₂ : ℝ} {x : Fin 3 → ℝ} (hx : 0 < x 0)
    (h₁ : 1 + k₁ * x 2 ≠ 0) (h₂ : 1 + k₂ * x 2 ≠ 0) :
    HasFDerivAt (p.fieldAt k₁ k₂)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (p.jacobianAt k₁ k₂ x))) x := by
  have e0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x
  have e1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x
  have e2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x
  have er : HasFDerivAt (fun y : Fin 3 → ℝ => max (y 0) 0 ^ p.r)
      ((p.r * x 0 ^ (p.r - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
      x :=
    (e0.rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq (p.max_rpow_eventuallyEq hx)
  have ei₁ := (hasDerivAt_inv h₁).comp_hasFDerivAt x ((e2.const_mul k₁).const_add 1)
  have ei₂ := (hasDerivAt_inv h₂).comp_hasFDerivAt x ((e2.const_mul k₂).const_add 1)
  have hK := p.K_pos.ne'
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · have hd := ((((e0.const_mul p.b₀).mul ei₁).mul
      (((e0.add e1).const_mul p.K⁻¹).const_sub 1)).sub (e0.const_mul p.a₀)).sub
      ((er.const_mul p.d₀).mul e2) |>.sub (((e0.const_mul p.e₀).mul e1).mul ei₂)
    convert hd using 1
    · funext y
      simp [fieldAt]
      ring
    · ext v
      simp only [Fin.zero_eta, Fin.isValue, jacobianAt, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.cons_mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.empty_mulVec, ContinuousLinearMap.proj_apply, Pi.mul_apply, Function.comp_apply,
        smul_add, neg_add_rev, smul_neg, Pi.add_apply, neg_smul, max_eq_left hx.le,
        sub_apply, add_apply,
        neg_apply, smul_apply, smul_eq_mul]
      set D₁ := 1 + k₁ * x 2
      set D₂ := 1 + k₂ * x 2
      field_simp
      ring
  · have hd := ((e1.const_mul p.a₁).neg.add (((e0.const_mul p.e₀).mul e1).mul ei₂)).sub
      ((e1.const_mul p.d₁).mul e2)
    convert hd using 1
    · funext y
      simp [fieldAt]
      ring
    · ext v
      simp only [Fin.mk_one, Fin.isValue, jacobianAt, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.cons_mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.empty_mulVec, ContinuousLinearMap.proj_apply, Pi.mul_apply, neg_smul, smul_neg,
        Function.comp_apply, smul_add, sub_apply,
        add_apply, neg_apply,
        smul_apply, smul_eq_mul]
      set D₂ := 1 + k₂ * x 2
      field_simp
      ring
  · have hd := ((e2.const_mul p.a₂).neg.add ((er.const_mul p.d₂).mul e2)).add
      ((e1.const_mul p.d₃).mul e2)
    convert hd using 1
    · funext y
      simp [fieldAt]
    · ext v
      simp [jacobianAt, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, max_eq_left hx.le]
      ring

-- At a state with `S > 0` and `1 + k₁ P, 1 + k₂ P ≠ 0`, the vector field is `C¹`.
theorem contDiffAt_fieldAt {k₁ k₂ : ℝ} {x : Fin 3 → ℝ} (hx : 0 < x 0) (h₁ : 1 + k₁ * x 2 ≠ 0)
    (h₂ : 1 + k₂ * x 2 ≠ 0) : ContDiffAt ℝ 1 (p.fieldAt k₁ k₂) x := by
  have c0 : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => y 0) x :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).contDiffAt
  have c1 : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => y 1) x :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).contDiffAt
  have c2 : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => y 2) x :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).contDiffAt
  have cr : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => max (y 0) 0 ^ p.r) x :=
    (c0.rpow_const_of_ne hx.ne').congr_of_eventuallyEq (p.max_rpow_eventuallyEq hx)
  have cd₁ : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => 1 + k₁ * y 2) x :=
    contDiffAt_const.add (contDiffAt_const.mul c2)
  have cd₂ : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => 1 + k₂ * y 2) x :=
    contDiffAt_const.add (contDiffAt_const.mul c2)
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact ((((contDiffAt_const.mul c0).div cd₁ h₁).mul
      (contDiffAt_const.sub ((c0.add c1).div_const _))).sub (contDiffAt_const.mul c0)).sub
      ((contDiffAt_const.mul cr).mul c2) |>.sub (((contDiffAt_const.mul c0).mul c1).div cd₂ h₂)
  · exact ((contDiffAt_const.mul c1).neg.add (((contDiffAt_const.mul c0).mul c1).div cd₂ h₂)).sub
      ((contDiffAt_const.mul c1).mul c2)
  · exact ((contDiffAt_const.mul c2).neg.add ((contDiffAt_const.mul cr).mul c2)).add
      ((contDiffAt_const.mul c1).mul c2)

-- An equilibrium with `S > 0`, `P ≥ 0` and a Hurwitz Jacobian matrix is locally exponentially
-- stable, and every state near it is the initial state of a solution on `[0, ∞)`.
theorem stable_of_isHurwitz {E : Fin 3 → ℝ} (hE0 : 0 < E 0) (hE2 : 0 ≤ E 2)
    (heq : p.field E = 0) (hJ : (p.jacobian E).IsHurwitz) :
    MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable p.field E ∧
      ∀ᶠ x₀ in 𝓝 E, ∃ z : ℝ → Fin 3 → ℝ, z 0 = x₀ ∧ p.IsSolution z := by
  have h₁ : 1 + p.k₁ * E 2 ≠ 0 := by have := p.k₁_pos; positivity
  have h₂ : 1 + p.k₂ * E 2 ≠ 0 := by have := p.k₂_pos; positivity
  obtain ⟨δ, C, α, hδ, hC, hα, h⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt heq
      (p.hasFDerivAt_fieldAt hE0 h₁ h₂) hJ (p.contDiffAt_fieldAt hE0 h₁ h₂)
  refine ⟨⟨δ, C, α, hδ, hC, hα, fun x hx hx0 t ht => (h (x 0) hx0).2 x hx rfl t ht⟩, ?_⟩
  filter_upwards [Metric.ball_mem_nhds E hδ] with x₀ hx₀
  obtain ⟨z, hz0, hz⟩ := (h x₀ (by simpa [dist_eq_norm] using hx₀)).1
  exact ⟨z, hz0, hz⟩

/-! ### Equilibria and their local stability -/

/-- **The susceptible-only equilibrium.** Let `b₀ > a₀` and `S₁ = K (1 - a₀ / b₀)`. Then
`S₁ > 0` and `E₁ = (S₁, 0, 0)` is an equilibrium of the dual-fear SIP model. If moreover
`a₁ > e₀ K (1 - a₀ / b₀)` and `a₂ > d₂ (K - a₀ K / b₀)ʳ`, then `E₁` is locally exponentially
stable (in particular Lyapunov stable and attracting the solutions that start near it), and every
state near `E₁` is the initial state of a solution on `[0, ∞)`.

The source's version: `E₁` is feasible for `b₀ > a₀` and locally asymptotically stable under
`a₀ < b₀`, `a₁ > e₀ K (1 - a₀ / b₀)` and `a₂ > d₂ (K - a₀ K / b₀)ʳ`.

Source: Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772, Section 4.1 (ii) and
Theorem 4.1; the stability statement is obtained here from Lyapunov's indirect method for a
vector field that is `C¹` near the equilibrium, whose Jacobian matrix at `E₁` is upper triangular
with diagonal entries `a₀ - b₀`, `e₀ S₁ - a₁` and `d₂ S₁ʳ - a₂`. -/
theorem susceptibleOnly (hb : p.a₀ < p.b₀) :
    0 < p.K * (1 - p.a₀ / p.b₀) ∧ p.field ![p.K * (1 - p.a₀ / p.b₀), 0, 0] = 0 ∧
      (p.e₀ * p.K * (1 - p.a₀ / p.b₀) < p.a₁ → p.d₂ * (p.K - p.a₀ * p.K / p.b₀) ^ p.r < p.a₂ →
        MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable p.field
            ![p.K * (1 - p.a₀ / p.b₀), 0, 0] ∧
          ∀ᶠ x₀ in 𝓝 ![p.K * (1 - p.a₀ / p.b₀), 0, 0],
            ∃ z : ℝ → Fin 3 → ℝ, z 0 = x₀ ∧ p.IsSolution z) := by
  have hb0 := p.b₀_pos
  have hK := p.K_pos
  have hS₁ : 0 < p.K * (1 - p.a₀ / p.b₀) := by
    have : p.a₀ / p.b₀ < 1 := (div_lt_one hb0).2 hb
    have : 0 < 1 - p.a₀ / p.b₀ := by linarith
    positivity
  have heq : p.field ![p.K * (1 - p.a₀ / p.b₀), 0, 0] = 0 := by
    ext i
    fin_cases i <;> simp [field, fieldAt]
    field_simp
    ring
  refine ⟨hS₁, heq, fun hI hP => p.stable_of_isHurwitz (by simpa using hS₁) (by simp) heq ?_⟩
  have hK' : p.K - p.a₀ * p.K / p.b₀ = p.K * (1 - p.a₀ / p.b₀) := by ring
  rw [hK'] at hP
  have hUT : (p.jacobian ![p.K * (1 - p.a₀ / p.b₀), 0, 0]).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [jacobian, jacobianAt]
  refine (Matrix.IsUpperTriangular.isHurwitz_iff hUT).2 fun i => ?_
  fin_cases i
  · simp [jacobian, jacobianAt]
    field_simp
    linarith
  · simp [jacobian, jacobianAt]
    linarith
  · simp [jacobian, jacobianAt, max_eq_left hS₁.le]
    linarith

/-- **Local stability under the Routh–Hurwitz conditions.** Let `E = (S, I, P)` be an equilibrium
of the dual-fear SIP model with `S > 0` and `P ≥ 0` (such as the predator-free equilibrium `E₂`,
the infection-free equilibrium `E₃` or the coexistence equilibrium `E₄`), and write the
characteristic polynomial of the Jacobian matrix `J(E)` as `λ³ + Ψ₁ λ² + Ψ₂ λ + Ψ₃`. If
`Ψ₁ > 0`, `Ψ₃ > 0` and `Ψ₁ Ψ₂ > Ψ₃`, then `E` is locally exponentially stable (in particular
Lyapunov stable and attracting the solutions that start near it), and every state near `E` is the
initial state of a solution on `[0, ∞)`.

The source's version: `E₂` is locally asymptotically stable when `A₃₃ < 0`, `A₁₁ < 0` and
`A₁₂ A₂₁ < 0`, `E₃` when `B₂₂ < 0`, `B₁₁ + B₃₃ < 0` and `B₁₁ B₃₃ - B₁₃ B₃₁ > 0`, where `Aᵢⱼ` and
`Bᵢⱼ` are the entries of the Jacobian matrices at `E₂` and `E₃`, and `E₄` when `Ψ₁ > 0`, `Ψ₃ > 0`
and `Ψ₁ Ψ₂ > Ψ₃`. Through the factorizations `(λ - A₃₃)(λ² - A₁₁ λ - A₁₂ A₂₁)` and
`(λ - B₂₂)(λ² - (B₁₁ + B₃₃) λ + B₁₁ B₃₃ - B₁₃ B₃₁)` of the characteristic polynomials at `E₂` and
`E₃`, the first two sets of conditions are equivalent to the Routh–Hurwitz conditions there.

Source: Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772, Theorems 4.2, 4.3 and
4.4; obtained here for every such equilibrium from the Routh–Hurwitz test for real `3 × 3`
matrices and Lyapunov's indirect method for vector fields that are `C¹` near the equilibrium. -/
theorem stable_of_routhHurwitz {E : Fin 3 → ℝ} (hE0 : 0 < E 0) (hE2 : 0 ≤ E 2)
    (heq : p.field E = 0) (hΨ₁ : 0 < (p.jacobian E).charpoly.coeff 2)
    (hΨ₃ : 0 < (p.jacobian E).charpoly.coeff 0)
    (hΨ : (p.jacobian E).charpoly.coeff 0 <
      (p.jacobian E).charpoly.coeff 2 * (p.jacobian E).charpoly.coeff 1) :
    MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable p.field E ∧
      ∀ᶠ x₀ in 𝓝 E, ∃ z : ℝ → Fin 3 → ℝ, z 0 = x₀ ∧ p.IsSolution z :=
  p.stable_of_isHurwitz hE0 hE2 heq
    ((Matrix.isHurwitz_iff_charpoly_coeff_fin_three _).2 ⟨hΨ₁, hΨ₃, hΨ⟩)

/-! ### The extinction state -/

/-- **The vector field is not `C¹` at the extinction state.** The aggregation term `S ↦ Sʳ` is not
differentiable at `S = 0` (from the right), and the vector field of the dual-fear SIP model is
not `C¹` at `E₀ = (0, 0, 0)`.

The source's version: the extinction equilibrium cannot be studied by linearization through the
Jacobian matrix, whose entries `J₁₁` and `J₃₁` are singular at the origin.

Source: Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772, Remark 4.1; the proof,
through the states `(0, 0, P)` with `P > 0`, at which the field is not differentiable, is derived
here. -/
theorem not_contDiffAt_extinction :
    ¬ DifferentiableWithinAt ℝ (fun S : ℝ => S ^ p.r) (Ici 0) 0 ∧ ¬ ContDiffAt ℝ 1 p.field 0 := by
  have hnd : ¬ DifferentiableWithinAt ℝ (fun S : ℝ => S ^ p.r) (Ici 0) 0 := by
    intro hd
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1
      (hd.hasDerivWithinAt.mono Ioi_subset_Ici_self)
    have hinf : Tendsto (fun S : ℝ => S ^ (p.r - 1)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith [p.r_lt_one])
    refine not_tendsto_nhds_of_tendsto_atTop (hinf.congr' ?_) _ hs
    filter_upwards [self_mem_nhdsWithin] with S (hS : 0 < S)
    rw [slope_def_field, Real.zero_rpow p.r_pos.ne', sub_zero, sub_zero,
      Real.rpow_sub_one hS.ne']
  refine ⟨hnd, fun hC => hnd ?_⟩
  -- the field is differentiable near `E₀`, in particular at some `(0, 0, P)` with `P > 0`
  have hev : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), DifferentiableAt ℝ p.field y :=
    (hC.eventually (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero
  have hline : Tendsto (fun P : ℝ => (![0, 0, P] : Fin 3 → ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun P : ℝ => (![0, 0, P] : Fin 3 → ℝ) := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp [continuous_const, continuous_id']
    have h00 : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by
      ext i
      fin_cases i <;> rfl
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h00] at h
  obtain ⟨P, hP, hPpos⟩ :=
    ((hline.eventually hev).and self_mem_nhdsWithin).exists
  have hPpos : 0 < P := hPpos
  -- so the `S` component along `s ↦ (s, 0, P)` is differentiable at `0`
  have hcurve : DifferentiableAt ℝ (fun s : ℝ => (![s, 0, P] : Fin 3 → ℝ)) 0 := by
    refine differentiableAt_pi.2 fun i => ?_
    fin_cases i <;> simp
  have h1 : DifferentiableAt ℝ (fun s : ℝ => p.field ![s, 0, P] 0) 0 :=
    differentiableAt_pi.1 (hP.comp (0 : ℝ) hcurve) 0
  have hA : DifferentiableAt ℝ
      (fun s : ℝ => p.b₀ * s / (1 + p.k₁ * P) * (1 - (s + 0) / p.K) - p.a₀ * s) 0 := by
    fun_prop
  have h2 : DifferentiableAt ℝ (fun s : ℝ => max s 0 ^ p.r) 0 := by
    have hdP : p.d₀ * P ≠ 0 := by have := p.d₀_pos; positivity
    have hd0 := p.d₀_pos.ne'
    have hP0 := hPpos.ne'
    have := (hA.sub h1).div_const (p.d₀ * P)
    convert this using 1
    funext s
    simp [field, fieldAt]
    field_simp
  exact h2.differentiableWithinAt.congr (fun s hs => by simp [max_eq_left (mem_Ici.1 hs)])
    (by simp)

end Params

end Domains.Biology.Ecology.DualFearSIP
