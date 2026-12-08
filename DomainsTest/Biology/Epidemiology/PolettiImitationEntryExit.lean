/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PolettiImitationEntryExit

/-!
# Tests for the entry–exit delay in the Poletti imitation-dynamics model

Values are computed from the definitions with the admissible parameters `P₁` (`βn = 5`,
`βa = 3/2`, `γ = 2`, `mn = 7`, `ma = 2`, `k = 3/4`, threshold `I_c = 3/20`); each strict
inequality of `Params.Admissible` is tested at a boundary parameter set where it fails.

* Rates and payoffs at `(S, I, x) = (1/3, 1/5, 1/4)` with `ρ = 6` and `ε = 1/7`.
* Explicit solutions: with no infectives the behavior follows a logistic curve (Eqs. (7)–(9)
  with `ρ = 6`; a wrong `ρ` fails at `t = 0`); with transmission rate `0` on `x = 0` the
  infectives decay as `I₀ e^{-2t}`; at `ε = 0` frozen `S`, `I` and a logistic `x` solve the fast
  system and the fast limit system. Each equation is also checked at `t = 0` (forward systems)
  or at `τ = -2` (fast limit system), with functions that jump at `0` or move only before
  `τ = -1`.
* Sheets of the arcs below, at and above the threshold, and entry–exit integrals along explicit
  infective curves: `s² / 4 - s / 2` (exit time `2`) and `s (s - 2) (s - 4)` (exit time `2`, while
  the zero `4` is not an exit time).
* Singular orbits with explicit slow arcs for non-admissible parameters with transmission rate
  `0` on a sheet: one with no switch, one with one switch, and, for each clause of
  `IsSingularOrbit`, an example that fails it.
* Membership in `singularOrbitSet` for explicit arcs, component by component.
* Non-degenerate checks: `P₂` (`ma = 3 ≠ γ`, `mn - ma = 4 ≠ βn`) for the threshold, the payoffs and
  admissibility; for `Ph` (`γ = 0`), moving solutions with `S + I = 0` of Eqs. (7)–(9) and of the
  fast system with `ε = 1/2`, and a logistic `x` off the sheets with `I ≡ 1/5` for `ρ = 6` and
  `ε = 1/7`; a slow-limit solution on the switching plane `I = I_c` with `x = 1/2`; and, for `Ps`, a
  singular orbit along which `S` moves, whose second arc starts at the exit value `S = -1/e`.
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.PolettiImitationEntryExit

open Domains.Biology.Epidemiology.PolettiImitationEntryExit
open MathlibExt.Biology.Dynamics.Logistic (logistic logistic_zero hasDerivAt_logistic
  logistic_denom_pos)

/-! ### Parameters, payoffs and rates -/

/-- **Admissible test parameters.** Admissible test parameters: `βn = 5`, `βa = 3/2`, `γ = 2`,
`mn = 7`, `ma = 2`, `k = 3/4`, so `I_c = 3/20`. -/
noncomputable def P₁ : Params where
  βn := 5
  βa := 3 / 2
  γ := 2
  mn := 7
  ma := 2
  k := 3 / 4

/-- **The test parameters are admissible.** `P₁` is admissible. -/
theorem P₁_admissible : P₁.Admissible := by
  constructor <;> norm_num [P₁]

/-- `βa = 0` violates only the positivity of `βa`. -/
example : ¬ (⟨5, 0, 2, 7, 2, 3 / 4⟩ : Params).Admissible := fun h => by
  have := h.βa_pos
  norm_num at this

/-- `βa = γ` violates only `βa < γ`. -/
example : ¬ (⟨5, 2, 2, 7, 2, 3 / 4⟩ : Params).Admissible := fun h => by
  have := h.βa_lt_γ
  norm_num at this

/-- `βn = γ` violates only `γ < βn`. -/
example : ¬ (⟨2, 3 / 2, 2, 7, 2, 3 / 4⟩ : Params).Admissible := fun h => by
  have := h.γ_lt_βn
  norm_num at this

/-- `ma = 0` violates only the positivity of `ma`. -/
example : ¬ (⟨5, 3 / 2, 2, 7, 0, 3 / 4⟩ : Params).Admissible := fun h => by
  have := h.ma_pos
  norm_num at this

/-- `ma = mn` violates only `ma < mn` (the threshold `k / 0 = 0` is below `1`). -/
example : ¬ (⟨5, 3 / 2, 2, 7, 7, 3 / 4⟩ : Params).Admissible := fun h => by
  have := h.ma_lt_mn
  norm_num at this

/-- `k = 0` violates only the positivity of `k`. -/
example : ¬ (⟨5, 3 / 2, 2, 7, 2, 0⟩ : Params).Admissible := fun h => by
  have := h.k_pos
  norm_num at this

/-- `k = mn - ma` violates only `k / (mn - ma) < 1`. -/
example : ¬ (⟨5, 3 / 2, 2, 7, 2, 5⟩ : Params).Admissible := fun h => by
  have := h.k_div_lt_one
  norm_num at this

/-- The threshold of `P₁` is `I_c = (3/4) / 5 = 3/20`. -/
example : threshold P₁ = 3 / 20 := by norm_num [threshold, P₁]

/-- Mean transmission rate at `x = 1/4`: `5/4 + (3/2)(3/4) = 19/8`. -/
example : transmission P₁ (1 / 4) = 19 / 8 := by norm_num [transmission, P₁]

/-- Payoffs at `I = 1/5`: `p_n = -7/5`, `p_a = -3/4 - 2/5 = -23/20`, gap `3/4 - 1 = -1/4`. -/
example : payoffNormal P₁ (1 / 5) = -7 / 5 ∧ payoffAltered P₁ (1 / 5) = -23 / 20 ∧
    payoffGap P₁ (1 / 5) = -1 / 4 := by
  norm_num [payoffNormal, payoffAltered, payoffGap, P₁]

/-- Rates at `(S, I, x) = (1/3, 1/5, 1/4)`: `S′ = -19/120` and `I′ = 19/120 - 2/5 = -29/120`. -/
example : susceptibleRate P₁ (1 / 3) (1 / 5) (1 / 4) = -19 / 120 ∧
    infectedRate P₁ (1 / 3) (1 / 5) (1 / 4) = -29 / 120 := by
  norm_num [susceptibleRate, infectedRate, transmission, P₁]

/-- Behavior rate with `ρ = 6` at `I = 1/5`, `x = 1/4`:
`(3/16)(-7/2)(1/5) + 6 (3/16)(-1/4) = -21/160 - 9/32 = -33/80`. -/
example : behaviorRate P₁ 6 (1 / 5) (1 / 4) = -33 / 80 := by
  norm_num [behaviorRate, payoffGap, P₁]

/-- Fast behavior rate with `ε = 1/7` at `I = 1/5`, `x = 1/4`:
`(1/7)(-21/160) + (3/16)(-1/4) = -21/320`. -/
example : fastBehaviorRate P₁ (1 / 7) (1 / 5) (1 / 4) = -21 / 320 := by
  norm_num [fastBehaviorRate, payoffGap, P₁]

/-- The SIR first integral and orbit at `S = e`: `orbitConstant 2 3 e (1/5) = 1/5 + e - 3/2` and
`orbitInfected 2 3 (1/7) e = 1/7 - e + 3/2`. -/
example : orbitConstant 2 3 (exp 1) (1 / 5) = 1 / 5 + exp 1 - 3 / 2 ∧
    orbitInfected 2 3 (1 / 7) (exp 1) = 1 / 7 - exp 1 + 3 / 2 := by
  constructor <;> simp [orbitConstant, orbitInfected]

/-! ### Solutions of the model and of its limit systems -/

/-- **Logistic curves solve the frequency equation.** The logistic curve
`x₀ e^{r t} / (1 + x₀ (e^{r t} - 1))` solves `x′ = x (1 - x) r` for `0 < x₀ ≤ 1`. -/
theorem hasDerivAt_logistic_one {r x₀ : ℝ} (h0 : 0 < x₀) (h1 : x₀ ≤ 1) (t : ℝ) :
    HasDerivAt (logistic r 1 x₀) (logistic r 1 x₀ t * (1 - logistic r 1 x₀ t) * r) t :=
  (hasDerivAt_logistic one_ne_zero (logistic_denom_pos one_pos h0 (Or.inr h1)).ne').congr_deriv
    (by rw [div_one]; ring)

/-- **An explicit solution of Eqs. (7)–(9).** With no infectives, `S ≡ 1/3`, `I ≡ 0`, and with
`ρ = 6` the behavior follows the logistic curve with rate `ρ k = 9/2` from `x₀ = 1/4`. -/
example : IsSolution P₁ 6 (fun _ => 1 / 3) (fun _ => 0) (logistic (9 / 2) 1 (1 / 4)) where
  hasDerivAt_susceptible t _ := by simpa [susceptibleRate] using hasDerivAt_const t (1 / 3 : ℝ)
  hasDerivAt_infected t _ := by simpa [infectedRate] using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_behavior t _ := (hasDerivAt_logistic_one (by norm_num) (by norm_num) t).congr_deriv
    (by simp only [behaviorRate, payoffGap, P₁]; ring)

/-- With `ρ = 7` the same curve is not a solution: at `t = 0` the behavior rate is
`7 (3/16)(3/4) = 63/64`, while the curve has slope `(9/2)(3/16) = 27/32`. -/
example : ¬ IsSolution P₁ 7 (fun _ => 1 / 3) (fun _ => 0) (logistic (9 / 2) 1 (1 / 4)) := by
  intro h
  have := (h.hasDerivAt_behavior 0 le_rfl).unique
    (hasDerivAt_logistic_one (r := 9 / 2) (by norm_num) (by norm_num) 0)
  rw [logistic_zero _ one_ne_zero] at this
  norm_num [behaviorRate, payoffGap, P₁] at this

/-- **An explicit solution of the fast system at `ε = 0`.** With `S ≡ 1/3`, `I ≡ 1/5` frozen, the
behavior follows the logistic curve with rate `k - (mn - ma) I = -1/4` from `x₀ = 1/4`. -/
example : IsFastSolution P₁ 0 (fun _ => 1 / 3) (fun _ => 1 / 5) (logistic (-1 / 4) 1 (1 / 4)) where
  hasDerivAt_susceptible τ _ := by simpa using hasDerivAt_const τ (1 / 3 : ℝ)
  hasDerivAt_infected τ _ := by simpa using hasDerivAt_const τ (1 / 5 : ℝ)
  hasDerivAt_behavior τ _ := (hasDerivAt_logistic_one (by norm_num) (by norm_num) τ).congr_deriv
    (by simp only [fastBehaviorRate, payoffGap, P₁]; ring)

/-- For `ε = 1/7` frozen `S` and `I` are not a solution of the fast system: `S′` would be
`(1/7) S′_slow ≠ 0`. -/
example : ¬ IsFastSolution P₁ (1 / 7) (fun _ => 1 / 3) (fun _ => 1 / 5)
    (logistic (-1 / 4) 1 (1 / 4)) := by
  intro h
  have := (h.hasDerivAt_susceptible 0 le_rfl).unique (hasDerivAt_const 0 (1 / 3 : ℝ))
  rw [logistic_zero _ one_ne_zero] at this
  norm_num [susceptibleRate, transmission, P₁] at this

/-- A constant state on the sheet `x = 1` with no infectives solves the slow limit system. -/
example : IsSlowLimitSolution P₁ (fun _ => 1 / 3) (fun _ => 0) (fun _ => 1) where
  hasDerivAt_susceptible t _ := by simpa [susceptibleRate] using hasDerivAt_const t (1 / 3 : ℝ)
  hasDerivAt_infected t _ := by simpa [infectedRate] using hasDerivAt_const t (0 : ℝ)
  constraint t _ := by simp

/-- Off the critical set (`x = 1/2`, `I = 0 ≠ I_c`) a constant state is not a solution of the slow
limit system: `x (1 - x) (k - (mn - ma) I) = (1/4)(3/4) ≠ 0`. -/
example : ¬ IsSlowLimitSolution P₁ (fun _ => 1 / 3) (fun _ => 0) (fun _ => 1 / 2) := by
  intro h
  have := h.constraint 0 le_rfl
  norm_num [payoffGap, P₁] at this

/-- **An explicit solution of the fast limit system** on all of `ℝ`: `S ≡ 1/3`, `I ≡ 1/5`, and the
logistic curve with rate `-1/4` from `x₀ = 1/4`. -/
example : IsFastLimitSolution P₁ (fun _ => 1 / 3) (fun _ => 1 / 5) (logistic (-1 / 4) 1 (1 / 4))
    where
  hasDerivAt_susceptible τ := hasDerivAt_const τ (1 / 3 : ℝ)
  hasDerivAt_infected τ := hasDerivAt_const τ (1 / 5 : ℝ)
  hasDerivAt_behavior τ := (hasDerivAt_logistic_one (by norm_num) (by norm_num) τ).congr_deriv
    (by simp only [payoffGap, P₁]; ring)

/-- The logistic curve with the opposite rate `1/4` is not a solution of the fast limit system at
`I = 1/5`, where `k - (mn - ma) I = -1/4`. -/
example : ¬ IsFastLimitSolution P₁ (fun _ => 1 / 3) (fun _ => 1 / 5)
    (logistic (1 / 4) 1 (1 / 4)) := by
  intro h
  have := (h.hasDerivAt_behavior 0).unique
    (hasDerivAt_logistic_one (r := 1 / 4) (by norm_num) (by norm_num) 0)
  rw [logistic_zero _ one_ne_zero] at this
  norm_num [payoffGap, P₁] at this

/-- In the fast limit system `S` is frozen: `S(τ) = τ` is not a solution. -/
example : ¬ IsFastLimitSolution P₁ (fun τ => τ) (fun _ => 1 / 5) (fun _ => 0) := fun h =>
  one_ne_zero ((h.hasDerivAt_susceptible 0).unique (hasDerivAt_id 0)).symm

/-- In the fast limit system `I` is frozen: `I(τ) = τ` is not a solution. -/
example : ¬ IsFastLimitSolution P₁ (fun _ => 1 / 3) (fun τ => τ) (fun _ => 0) := fun h =>
  one_ne_zero ((h.hasDerivAt_infected 0).unique (hasDerivAt_id 0)).symm

/-- **Test parameters with no transmission under altered behavior.** `βn = 1`, `βa = 0`, `γ = 2`:
on `x = 0` the infectives decay as `I(t) = I₀ e^{-2t}`. -/
noncomputable def Pa : Params := ⟨1, 0, 2, 7, 2, 3 / 4⟩

/-- **An explicit solution of Eqs. (7)–(9) with infectives.** For `Pa` on the sheet `x ≡ 0`, with
`S ≡ 1/3`, the infectives `I(t) = e^{-2t}/5` solve Eq. (8) with transmission rate `βa = 0`. -/
example : IsSolution Pa 6 (fun _ => 1 / 3) (fun t => 1 / 5 * exp (-(2 * t))) (fun _ => 0) where
  hasDerivAt_susceptible t _ := by
    simpa [susceptibleRate, transmission, Pa] using hasDerivAt_const t (1 / 3 : ℝ)
  hasDerivAt_infected t _ :=
    (((hasDerivAt_id t).const_mul 2).neg.exp.const_mul (1 / 5)).congr_deriv
      (by simp only [infectedRate, transmission, Pa, id, Pi.neg_apply]; ring)
  hasDerivAt_behavior t _ := by simpa [behaviorRate] using hasDerivAt_const t (0 : ℝ)

/-! ### Each equation is required at every time of its domain

Each example checks one equation at `t = 0` (forward systems) or at `τ = -2` (the fast limit
system), with functions that jump at `0` or move only before `τ = -1`. -/

/-- **A jump at zero has no derivative.** A function equal to a continuous `g` on `(0, ∞)` but not
at `0` has no derivative at `0`. -/
theorem not_hasDerivAt_jump {a v : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (h0 : a ≠ g 0) :
    ¬ HasDerivAt (fun t => if t ≤ 0 then a else g t) v 0 := fun h => by
  have h1 := h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 : Tendsto (fun t => if t ≤ 0 then a else g t) (𝓝[>] 0) (𝓝 (g 0)) :=
    ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by simp [not_le.2 ht])
  exact h0 (by simpa using tendsto_nhds_unique h1 h2)

/-- **Derivative of the jump function after zero.** On `(0, ∞)` the jump function has the derivative
of `g`. -/
theorem hasDerivAt_jump {a v t : ℝ} {g : ℝ → ℝ} (ht : 0 < t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => if s ≤ 0 then a else g s) v t :=
  hg.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) => by
    simp [not_le.2 hs])

/-- **Logistic curves are continuous.** -/
theorem continuous_logistic_one {r x₀ : ℝ} (h0 : 0 < x₀) (h1 : x₀ ≤ 1) :
    Continuous (logistic r 1 x₀) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_logistic_one h0 h1 t).continuousAt

/-- Eq. (7) is required at `t = 0`. -/
example : ¬ IsSolution P₁ 6 (fun t => if t ≤ 0 then 1 else 1 / 3) (fun _ => 0)
    (logistic (9 / 2) 1 (1 / 4)) := fun h =>
  not_hasDerivAt_jump continuous_const (by norm_num) (h.hasDerivAt_susceptible 0 le_rfl)

/-- Eq. (8) is required at `t = 0`. -/
example : ¬ IsSolution P₁ 6 (fun _ => 0) (fun t => if t ≤ 0 then 1 else 0) (fun _ => 0) :=
  fun h => not_hasDerivAt_jump continuous_const (by norm_num) (h.hasDerivAt_infected 0 le_rfl)

/-- Eq. (9) is required at `t = 0`. -/
example : ¬ IsSolution P₁ 6 (fun _ => 1 / 3) (fun _ => 0)
    (fun t => if t ≤ 0 then 1 else logistic (9 / 2) 1 (1 / 4) t) := fun h =>
  not_hasDerivAt_jump (continuous_logistic_one (by norm_num) (by norm_num))
    (by rw [logistic_zero _ one_ne_zero]; norm_num) (h.hasDerivAt_behavior 0 le_rfl)

/-- Eq. (13) is required at `τ = 0`. -/
example : ¬ IsFastSolution P₁ 0 (fun t => if t ≤ 0 then 1 else 1 / 3) (fun _ => 1 / 5)
    (logistic (-1 / 4) 1 (1 / 4)) := fun h =>
  not_hasDerivAt_jump continuous_const (by norm_num) (h.hasDerivAt_susceptible 0 le_rfl)

/-- Eq. (14) is required at `τ = 0`. -/
example : ¬ IsFastSolution P₁ 0 (fun _ => 1 / 3) (fun t => if t ≤ 0 then 1 else 1 / 5)
    (fun _ => 0) := fun h =>
  not_hasDerivAt_jump continuous_const (by norm_num) (h.hasDerivAt_infected 0 le_rfl)

/-- Eq. (15) is required at `τ = 0`. -/
example : ¬ IsFastSolution P₁ 0 (fun _ => 1 / 3) (fun _ => 1 / 5)
    (fun t => if t ≤ 0 then 1 else logistic (-1 / 4) 1 (1 / 4) t) := fun h =>
  not_hasDerivAt_jump (continuous_logistic_one (by norm_num) (by norm_num))
    (by rw [logistic_zero _ one_ne_zero]; norm_num) (h.hasDerivAt_behavior 0 le_rfl)

/-- Eq. (16) is required at `t = 0`. -/
example : ¬ IsSlowLimitSolution P₁ (fun t => if t ≤ 0 then 1 else 1 / 3) (fun _ => 0)
    (fun _ => 1) := fun h =>
  not_hasDerivAt_jump continuous_const (by norm_num) (h.hasDerivAt_susceptible 0 le_rfl)

/-- Eq. (17) is required at `t = 0`. -/
example : ¬ IsSlowLimitSolution P₁ (fun _ => 0) (fun t => if t ≤ 0 then 1 else 0)
    (fun _ => 1) := fun h =>
  not_hasDerivAt_jump continuous_const (by norm_num) (h.hasDerivAt_infected 0 le_rfl)

/-- Eq. (18) is required at `t = 0`: the state starts off the critical set at `x = 1/2`. -/
example : ¬ IsSlowLimitSolution P₁ (fun _ => 1 / 3) (fun _ => 0)
    (fun t => if t ≤ 0 then 1 / 2 else 1) := fun h => by
  have := h.constraint 0 le_rfl
  norm_num [payoffGap, P₁] at this

/-- **Slope of the early-moving function.** Before `τ = -1` the function `τ ↦ τ + c` has slope `1`.
-/
theorem hasDerivAt_early {c d : ℝ} :
    HasDerivAt (fun τ : ℝ => if τ < -1 then τ + c else d) 1 (-2) :=
  ((hasDerivAt_id (-2 : ℝ)).add_const c).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Iio_mem_nhds (by norm_num : (-2 : ℝ) < -1))
      fun τ (hτ : τ < -1) => by simp [hτ])

/-- Eq. (19) is required for `τ < 0`. -/
example : ¬ IsFastLimitSolution P₁ (fun τ => if τ < -1 then τ + 0 else 0) (fun _ => 1 / 5)
    (fun _ => 0) := fun h =>
  one_ne_zero ((h.hasDerivAt_susceptible (-2)).unique hasDerivAt_early).symm

/-- Eq. (20) is required for `τ < 0`. -/
example : ¬ IsFastLimitSolution P₁ (fun _ => 1 / 3) (fun τ => if τ < -1 then τ + 0 else 0)
    (fun _ => 0) := fun h =>
  one_ne_zero ((h.hasDerivAt_infected (-2)).unique hasDerivAt_early).symm

/-- Eq. (21) is required for `τ < 0`: `x = τ + 3` passes through `x = 1` at `τ = -2` with slope
`1`, while the field vanishes there. -/
example : ¬ IsFastLimitSolution P₁ (fun _ => 1 / 3) (fun _ => 1 / 5)
    (fun τ => if τ < -1 then τ + 3 else 0) := fun h => by
  have := (h.hasDerivAt_behavior (-2)).unique hasDerivAt_early
  norm_num at this

/-! ### Sheets, entry–exit integrals and exit times -/

/-- Sheets of the arcs: with `I₀ = 1/10 < I_c` the arcs lie on `x = 1, 0, 1`; with
`I₀ = 1/5 > I_c` and at the threshold `I₀ = I_c = 3/20` they lie on `x = 0, 1`. -/
example : sheet P₁ (1 / 10) 0 = 1 ∧ sheet P₁ (1 / 10) 1 = 0 ∧ sheet P₁ (1 / 10) 2 = 1 ∧
    sheet P₁ (1 / 5) 0 = 0 ∧ sheet P₁ (1 / 5) 1 = 1 ∧ sheet P₁ (3 / 20) 0 = 0 := by
  norm_num [sheet, threshold, P₁, Nat.even_add_one]

/-- **Affine infective curve.** A decreasing affine infective curve `I(t) = 1/4 - t/10`. -/
noncomputable def affineI : ℝ → ℝ := fun t => 1 / 4 - t / 10

/-- **Entry–exit integral along the affine curve.** Along `affineI` the entry–exit integral is
`∫₀^s (t/2 - 1/2) dt = s²/4 - s/2`. -/
theorem entryExitAltered_affineI (s : ℝ) : entryExitAltered P₁ affineI s = s ^ 2 / 4 - s / 2 := by
  have h : ∀ t, HasDerivAt (fun t : ℝ => t ^ 2 / 4 - t / 2) (payoffGap P₁ (affineI t)) t :=
    fun t => (((hasDerivAt_pow 2 t).div_const 4).sub ((hasDerivAt_id t).div_const 2)).congr_deriv
      (by simp only [payoffGap, affineI, P₁]; ring)
  rw [entryExitAltered, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((by unfold payoffGap affineI; fun_prop : Continuous fun t => payoffGap P₁ (affineI t))
      |>.intervalIntegrable 0 s)]
  ring

/-- The two entry–exit integrals along `affineI` at `s = 1`: `I₀ = -1/4` and `I₁ = 1/4`. -/
example : entryExitAltered P₁ affineI 1 = -1 / 4 ∧ entryExitNormal P₁ affineI 1 = 1 / 4 := by
  have h := entryExitAltered_affineI 1
  refine ⟨by rw [h]; norm_num, ?_⟩
  rw [entryExitAltered] at h
  rw [entryExitNormal, h]
  norm_num

/-- Along `affineI` the first positive zero of the entry–exit integral is `2`. -/
example : IsExitTime P₁ affineI 2 := by
  refine ⟨by norm_num, by rw [entryExitAltered_affineI]; norm_num, fun s hs => ?_⟩
  rw [entryExitAltered_affineI]
  nlinarith [hs.1, hs.2]

/-- `1` is not an exit time along `affineI`: the integral there is `-1/4`. -/
example : ¬ IsExitTime P₁ affineI 1 := fun h => by
  have := h.2.1
  rw [entryExitAltered_affineI] at this
  norm_num at this

/-- `0` is not an exit time: exit times are positive. -/
example : ¬ IsExitTime P₁ affineI 0 := fun h => lt_irrefl _ h.1

/-- **Infective curve with two zeros of the entry–exit integral.** An infective curve along which
the entry–exit integral is `s³ - 6 s² + 8 s`, with positive zeros `2` and `4`. -/
noncomputable def cubicI : ℝ → ℝ := fun t => (3 / 4 - (3 * t ^ 2 - 12 * t + 8)) / 5

/-- **Entry–exit integral along the cubic curve.** Along `cubicI` the entry–exit integral is
`s³ - 6 s² + 8 s = s (s - 2) (s - 4)`. -/
theorem entryExitAltered_cubicI (s : ℝ) :
    entryExitAltered P₁ cubicI s = s ^ 3 - 6 * s ^ 2 + 8 * s := by
  have h : ∀ t, HasDerivAt (fun t : ℝ => t ^ 3 - 6 * t ^ 2 + 8 * t) (payoffGap P₁ (cubicI t)) t :=
    fun t => (((hasDerivAt_pow 3 t).sub ((hasDerivAt_pow 2 t).const_mul 6)).add
      ((hasDerivAt_id t).const_mul 8)).congr_deriv
      (by simp only [payoffGap, cubicI, P₁]; ring)
  rw [entryExitAltered, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((by unfold payoffGap cubicI; fun_prop : Continuous fun t => payoffGap P₁ (cubicI t))
      |>.intervalIntegrable 0 s)]
  ring

/-- Along `cubicI`, `2` is the exit time: the integral `s (s - 2) (s - 4)` is positive on
`(0, 2)`. -/
example : IsExitTime P₁ cubicI 2 := by
  refine ⟨by norm_num, by rw [entryExitAltered_cubicI]; norm_num, fun s hs => ?_⟩
  rw [entryExitAltered_cubicI]
  have : 0 < s * (2 - s) * (4 - s) := mul_pos (mul_pos hs.1 (by linarith [hs.2]))
    (by linarith [hs.2])
  nlinarith

/-- Along `cubicI`, `4` is a zero but not the exit time: the integral already vanishes at `2`. -/
example : ¬ IsExitTime P₁ cubicI 4 := fun h =>
  h.2.2 2 ⟨by norm_num, by norm_num⟩ (by rw [entryExitAltered_cubicI]; norm_num)

/-! ### Singular orbits with explicit slow arcs

With transmission rate `0` on a sheet, the slow flow there is explicit: `S` is constant and
`I(t) = I₀ e^{-γ t}`. The parameter sets below keep the payoffs of `P₁` (`I_c = 3/20`,
`k - (mn - ma) I = 3/4 - 5 I`) and set a transmission rate to `0`. -/

/-- **Test parameters with no transmission under normal behavior.** `βn = 0`, `βa = 1`, `γ = 2`:
explicit slow flow on `x = 1`. -/
noncomputable def P₀ : Params := ⟨0, 1, 2, 7, 2, 3 / 4⟩

/-- **Test parameters with no transmission on either sheet.** `βn = βa = 0`, `γ = 2`: explicit slow
flows on both sheets. -/
noncomputable def P₀₀ : Params := ⟨0, 0, 2, 7, 2, 3 / 4⟩

/-- **Test parameters with growing infectives.** `βn = 0`, `βa = 1`, `γ = -1`: on `x = 1` the
infectives grow, `I(t) = I₀ e^{t}`. -/
noncomputable def Pg : Params := ⟨0, 1, -1, 7, 2, 3 / 4⟩

/-- **Exponential infective curve.** The infective curve `I₀ e^{-γ t}`. -/
noncomputable def expArc (I₀ γ : ℝ) : ℝ → ℝ := fun t => I₀ * exp (-(γ * t))

/-- **Exponential arcs are slow orbits without transmission.** On a sheet `x = b` with transmission
rate `0`, `(S₀, I₀ e^{-γ t})` solves the slow limit system. -/
theorem isSlowLimitSolution_expArc (P : Params) {b : ℝ} (hb : b = 0 ∨ b = 1)
    (htr : transmission P b = 0) (S₀ I₀ : ℝ) :
    IsSlowLimitSolution P (fun _ => S₀) (expArc I₀ P.γ) (fun _ => b) where
  hasDerivAt_susceptible t _ := by
    simpa [susceptibleRate, htr] using hasDerivAt_const t S₀
  hasDerivAt_infected t _ :=
    (((hasDerivAt_id t).const_mul P.γ).neg.exp.const_mul I₀).congr_deriv
      (by simp only [infectedRate, htr, expArc, id, Pi.neg_apply]; ring)
  constraint t _ := by rcases hb with rfl | rfl <;> simp

/-- **Positive integrand, positive entry–exit integral.** A positive integrand on `(0, ∞)` gives a
positive entry–exit integral. -/
theorem entryExitAltered_pos {P : Params} {I : ℝ → ℝ} (hI : Continuous I)
    (h : ∀ t, 0 < t → 0 < payoffGap P (I t)) {s : ℝ} (hs : 0 < s) :
    0 < entryExitAltered P I s :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by unfold payoffGap; fun_prop : Continuous fun t => payoffGap P (I t)).intervalIntegrable
      0 s) (fun t ht => h t ht.1) hs

/-- **Exponential arcs are continuous.** -/
theorem continuous_expArc (I₀ γ : ℝ) : Continuous (expArc I₀ γ) := by
  unfold expArc
  fun_prop

/-- **A singular orbit with no switch, explicit.** For `P₀` from `(1/3, 1/10)`: `I₀ < I_c`, so the
only arc lies on `x = 1`, where `I(t) = e^{-2t}/10` keeps `3/4 - 5 I > 0`. -/
example : IsSingularOrbit P₀ (1 / 3) (1 / 10) 0 (fun _ _ => 1 / 3) (fun _ => expArc (1 / 10) 2)
    (fun _ => 0) where
  isSlowLimitSolution j hj := by
    obtain rfl := Nat.le_zero.1 hj
    rw [show sheet P₀ (1 / 10) 0 = 1 by norm_num [sheet, threshold, P₀]]
    exact isSlowLimitSolution_expArc P₀ (Or.inr rfl) (by norm_num [transmission, P₀]) _ _
  start := ⟨rfl, by simp [expArc]⟩
  isExitTime j hj := absurd hj (Nat.not_lt_zero j)
  succ j hj := absurd hj (Nat.not_lt_zero j)
  sheet_last := by norm_num [sheet, threshold, P₀]
  last_ne_zero s hs := (entryExitAltered_pos (continuous_expArc _ _) (fun t ht => by
    have : exp (-(2 * t)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    norm_num [payoffGap, expArc, P₀]
    linarith) hs).ne'

/-- Not a singular orbit: a frozen infective level `I ≡ 1/10` is no slow orbit on `x = 1`
(`I′ = -γ I ≠ 0` there). -/
example : ¬ IsSingularOrbit P₀ (1 / 3) (1 / 10) 0 (fun _ _ => 1 / 3) (fun _ _ => 1 / 10)
    (fun _ => 0) := fun h => by
  have := ((h.isSlowLimitSolution 0 le_rfl).hasDerivAt_infected 0 le_rfl).unique
    (hasDerivAt_const 0 (1 / 10 : ℝ))
  rw [show sheet P₀ (1 / 10) 0 = 1 by norm_num [sheet, threshold, P₀]] at this
  norm_num [infectedRate, transmission, P₀] at this

/-- Not a singular orbit from `(1/2, 1/10)`: the arc starts at `S = 1/3`. -/
example : ¬ IsSingularOrbit P₀ (1 / 2) (1 / 10) 0 (fun _ _ => 1 / 3) (fun _ => expArc (1 / 10) 2)
    (fun _ => 0) := fun h => by
  have := h.start.1
  norm_num at this

/-- Not a singular orbit from `(1/3, 1/20)`: the arc starts at `I = 1/10` (both start values lie
below `I_c`, on the same sheet). -/
example : ¬ IsSingularOrbit P₀ (1 / 3) (1 / 20) 0 (fun _ _ => 1 / 3) (fun _ => expArc (1 / 10) 2)
    (fun _ => 0) := fun h => by
  have := h.start.2
  norm_num [expArc] at this

/-- Not a singular orbit: starting at the threshold `I₀ = I_c = 3/20` the first arc lies on
`x = 0`, so a single arc does not end on `x = 1`. -/
example : ¬ IsSingularOrbit P₀₀ (1 / 3) (3 / 20) 0 (fun _ _ => 1 / 3) (fun _ => expArc (3 / 20) 2)
    (fun _ => 0) := fun h => by
  have := h.sheet_last
  norm_num [sheet, threshold, P₀₀] at this

/-- **Entry–exit integral along growing infectives.** The entry–exit integral along
`I(t) = e^{t}/20` for `Pg`: `(3/4) s - (e^s - 1)/4`. -/
theorem entryExitAltered_Pg (s : ℝ) :
    entryExitAltered Pg (expArc (1 / 20) (-1)) s = 3 / 4 * s - (exp s - 1) / 4 := by
  have h : ∀ t, HasDerivAt (fun t => 3 / 4 * t - exp t / 4)
      (payoffGap Pg (expArc (1 / 20) (-1) t)) t := fun t =>
    (((hasDerivAt_id t).const_mul (3 / 4)).sub ((Real.hasDerivAt_exp t).div_const 4)).congr_deriv
      (by simp only [payoffGap, expArc, Pg]; ring_nf)
  rw [entryExitAltered, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((by unfold payoffGap; exact continuous_const.sub (continuous_const.mul
      (continuous_expArc _ _)) : Continuous fun t => payoffGap Pg (expArc (1 / 20) (-1) t))
      |>.intervalIntegrable 0 s)]
  simp only [mul_zero, exp_zero]
  ring

/-- Not a singular orbit: for `Pg` the infectives on `x = 1` grow, `I(t) = e^{t}/20`, and the
entry–exit integral `(3/4) s - (e^s - 1)/4` is nonnegative at `s = 1` and nonpositive at `s = 6`,
so it vanishes at some `s ∈ [1, 6]`. -/
example : ¬ IsSingularOrbit Pg (1 / 3) (1 / 20) 0 (fun _ _ => 1 / 3) (fun _ => expArc (1 / 20) (-1))
    (fun _ => 0) := fun h => by
  have hc : ContinuousOn (fun s => 3 / 4 * s - (exp s - 1) / 4) (Icc 1 6) := by fun_prop
  have h1 : 0 ≤ 3 / 4 * (1 : ℝ) - (exp 1 - 1) / 4 := by
    have hh : 1 / 2 ≤ exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2) : ℝ)]
    have hm : exp (1 / 2) * exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; norm_num
    have hp : 0 < exp (1 / 2) := exp_pos _
    have h2 : exp (1 / 2) ≤ 2 := by nlinarith
    have : exp 1 = exp (1 / 2) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have h6 : 3 / 4 * (6 : ℝ) - (exp 6 - 1) / 4 ≤ 0 := by
    have h2 : (3 : ℝ) ≤ exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : exp 6 = exp 2 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have := pow_le_pow_left₀ (by norm_num) h2 3
    nlinarith
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc' (by norm_num) hc ⟨h6, h1⟩
  exact h.last_ne_zero s (by linarith [hs.1]) (by rw [entryExitAltered_Pg]; exact hz)

/-- **Entry–exit integral along decaying infectives.** For `P₀₀` along `I(t) = e^{-2t}/5` the
entry–exit integral is `∫₀^t (3/4 - e^{-2s}) ds = (3/4) t + e^{-2t}/2 - 1/2`. -/
theorem entryExitAltered_P₀₀ (t : ℝ) :
    entryExitAltered P₀₀ (expArc (1 / 5) 2) t = 3 / 4 * t + exp (-(2 * t)) / 2 - 1 / 2 := by
  have h : ∀ s, HasDerivAt (fun s => 3 / 4 * s + exp (-(2 * s)) / 2)
      (payoffGap P₀₀ (expArc (1 / 5) 2 s)) s := fun s =>
    (((hasDerivAt_id s).const_mul (3 / 4)).add
      (((hasDerivAt_id s).const_mul 2).neg.exp.div_const 2)).congr_deriv
      (by simp only [payoffGap, expArc, P₀₀, id, Pi.neg_apply]; ring)
  rw [entryExitAltered, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    ((by unfold payoffGap; exact continuous_const.sub (continuous_const.mul
      (continuous_expArc _ _)) : Continuous fun s => payoffGap P₀₀ (expArc (1 / 5) 2 s))
      |>.intervalIntegrable 0 t)]
  simp only [mul_zero, neg_zero, exp_zero]
  ring

/-- **Exit time of the decaying arc.** For `P₀₀` from `(1/3, 1/5)` the arc `I(t) = e^{-2t}/5` on
`x = 0` has an exit time `t₁`, and `I(t₁) < I_c = 3/20`. -/
theorem exists_exit_P₀₀ :
    ∃ t₁, IsExitTime P₀₀ (expArc (1 / 5) 2) t₁ ∧ expArc (1 / 5) 2 t₁ < 3 / 20 := by
  set q := fun t => payoffGap P₀₀ (expArc (1 / 5) 2 t)
  have hq : ∀ t, q t = 3 / 4 - exp (-(2 * t)) := fun t => by
    simp only [q, payoffGap, expArc, P₀₀]
    ring
  have hcont : ContinuousOn q (Ici 0) :=
    (continuous_const.sub (continuous_const.mul (continuous_expArc _ _))).continuousOn
  have hmono : StrictMonoOn q (Ici 0) := fun a _ b _ hab => by
    rw [hq, hq]
    have := exp_lt_exp.2 (show -(2 * b) < -(2 * a) by linarith)
    linarith
  have h0 : q 0 < 0 := by
    rw [hq]
    norm_num
  have htop : Tendsto (fun t => ∫ s in (0 : ℝ)..t, q s) atTop atTop := by
    have hF : ∀ t, ∫ s in (0 : ℝ)..t, q s = 3 / 4 * t + exp (-(2 * t)) / 2 - 1 / 2 :=
      entryExitAltered_P₀₀
    simp only [hF]
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right atTop (-1 / 2)
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 4)))
    have := exp_pos (-(2 * t))
    simp only [id]
    linarith
  obtain ⟨t₁, ⟨ht₁, hz⟩, huniq⟩ :=
    MathlibExt.RunningIntegralZero.existsUnique_pos_integral_eq_zero hcont hmono h0 htop
  have hpos := MathlibExt.RunningIntegralZero.pos_of_integral_eq_zero (q := q) ht₁
    (hcont.mono Icc_subset_Ici_self) (hmono.mono Icc_subset_Ici_self) hz
  refine ⟨t₁, ⟨ht₁, hz, fun s hs hs0 => (ne_of_lt hs.2) (huniq s ⟨hs.1, hs0⟩)⟩, ?_⟩
  simp only [q, payoffGap, P₀₀] at hpos
  linarith

/-- **A singular orbit with one switch, explicit.** For `P₀₀` from `(1/3, 1/5)`: `I₀ > I_c`, so
the first arc `I(t) = e^{-2t}/5` lies on `x = 0` up to its exit time `t₁`; the final arc
`I(t₁) e^{-2t}` lies on `x = 1` and stays below `I_c`. -/
example : ∃ (I : ℕ → ℝ → ℝ) (τ : ℕ → ℝ),
    IsSingularOrbit P₀₀ (1 / 3) (1 / 5) 1 (fun _ _ => 1 / 3) I τ := by
  obtain ⟨t₁, hex, hlt⟩ := exists_exit_P₀₀
  refine ⟨fun j => if j = 0 then expArc (1 / 5) 2 else expArc (expArc (1 / 5) 2 t₁) 2,
    fun _ => t₁, ⟨fun j hj => ?_, ⟨rfl, by simp [expArc]⟩, fun j hj => ?_, fun j hj => ?_, ?_,
    fun s hs => ?_⟩⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · rw [show sheet P₀₀ (1 / 5) 0 = 0 by norm_num [sheet, threshold, P₀₀]]
      exact isSlowLimitSolution_expArc P₀₀ (Or.inl rfl) (by norm_num [transmission, P₀₀]) _ _
    · rw [show sheet P₀₀ (1 / 5) 1 = 1 by norm_num [sheet, threshold, P₀₀]]
      exact isSlowLimitSolution_expArc P₀₀ (Or.inr rfl) (by norm_num [transmission, P₀₀]) _ _
  · obtain rfl := Nat.lt_one_iff.1 hj
    simpa using hex
  · obtain rfl := Nat.lt_one_iff.1 hj
    simp [expArc]
  · norm_num [sheet, threshold, P₀₀]
  · simp only [one_ne_zero, ite_false]
    refine (entryExitAltered_pos (continuous_expArc _ _) (fun t ht => ?_) hs).ne'
    have he : exp (-(2 * t)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have hI : 0 < expArc (1 / 5) 2 t₁ := by
      unfold expArc
      positivity
    have : expArc (expArc (1 / 5) 2 t₁) 2 t ≤ expArc (1 / 5) 2 t₁ := by
      unfold expArc at hI ⊢
      nlinarith
    simp only [payoffGap, P₀₀]
    linarith

/-- Not a singular orbit: `2` is no exit time of the first arc, where the entry–exit integral is
`1 + e^{-4}/2 > 0`. -/
example : ¬ IsSingularOrbit P₀₀ (1 / 3) (1 / 5) 1 (fun _ _ => 1 / 3)
    (fun j => if j = 0 then expArc (1 / 5) 2 else expArc (expArc (1 / 5) 2 2) 2)
    (fun _ => 2) := fun h => by
  have h2 := (h.isExitTime 0 one_pos).2.1
  simp only [↓reduceIte, entryExitAltered_P₀₀] at h2
  have hp := exp_pos (-(2 * 2 : ℝ))
  norm_num at h2 hp
  linarith

/-- Not a singular orbit: the second arc does not start at the exit value `S = 1/3` of the
first. -/
example (I : ℕ → ℝ → ℝ) (τ : ℕ → ℝ) :
    ¬ IsSingularOrbit P₀₀ (1 / 3) (1 / 5) 1 (fun j _ => if j = 0 then 1 / 3 else 1 / 2) I τ :=
  fun h => by
    have := (h.succ 0 one_pos).1
    norm_num at this

/-- Not a singular orbit: the second arc starts at half the exit value of `I`. -/
example (τ : ℕ → ℝ) : ¬ IsSingularOrbit P₀₀ (1 / 3) (1 / 5) 1 (fun _ _ => 1 / 3)
    (fun j => if j = 0 then expArc (1 / 5) 2 else expArc (expArc (1 / 5) 2 (τ 0) / 2) 2) τ :=
  fun h => by
    have := (h.succ 0 one_pos).2
    have hp := exp_pos (-(2 * τ 0))
    simp only [zero_add, one_ne_zero, ↓reduceIte, expArc, mul_zero, neg_zero, exp_zero,
      mul_one] at this
    linarith

/-! ### The singular orbit as a set

Explicit arcs (no ODE is needed for the set): from `(S₀, I₀, x₀) = (-1, 1/10, 1/2)` with `P₁`
(`I₀ < I_c`, so arc `0` lies on `x = 1` and arc `1` would lie on `x = 0`), the first arc is
`(t, 1, 1)` for `t ∈ [0, 1]`, it jumps at `(1, 1)`, and the final arc is `(10 + t, 2, 1)`,
`t ≥ 0`. -/

/-- **Coordinates of a vertical segment.** Points of a vertical segment keep their `S` and `I`
coordinates. -/
theorem mem_segment_vertical {s i u v : ℝ} {p : ℝ × ℝ × ℝ}
    (h : p ∈ segment ℝ (s, i, u) (s, i, v)) : p.1 = s ∧ p.2.1 = i ∧ p.2.2 ∈ segment ℝ u v := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  refine ⟨?_, ?_, a, b, ha, hb, hab, rfl⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [← add_mul, hab, one_mul]
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    rw [← add_mul, hab, one_mul]

/-- **Points of a vertical segment.** A point between the ends of a vertical segment lies on it. -/
theorem vertical_mem_segment {s i u v w : ℝ} (hw : w ∈ segment ℝ u v) :
    (s, i, w) ∈ segment ℝ (s, i, u) (s, i, v) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  refine ⟨a, b, ha, hb, hab, ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← add_mul, hab, one_mul]

/-- **Explicit susceptible arcs.** Arcs `S j t = 10 j + t`. -/
def arcS : ℕ → ℝ → ℝ := fun j t => 10 * j + t

/-- **Explicit infective arcs.** Arcs `I j t = 1 + j`. -/
def arcI : ℕ → ℝ → ℝ := fun j _ => 1 + j

/-- **Explicit exit times.** Exit times `τ j = 1 + j`. -/
def arcτ : ℕ → ℝ := fun j => 1 + j

/-- **Sheets from `I₀ = 1/10`.** The arcs `0` and `1` lie on `x = 1` and `x = 0`. -/
theorem sheet_P₁_tenth : sheet P₁ (1 / 10) 0 = 1 ∧ sheet P₁ (1 / 10) 1 = 0 := by
  norm_num [sheet, threshold, P₁]

/-- **Singular set of the explicit arcs.** The singular set of the explicit arcs. -/
noncomputable abbrev setX : Set (ℝ × ℝ × ℝ) :=
  singularOrbitSet P₁ (-1) (1 / 10) (1 / 2) 1 arcS arcI arcτ

/-- **Membership in the explicit singular set.** Membership in `setX`, component by component. -/
theorem mem_setX {p : ℝ × ℝ × ℝ} : p ∈ setX ↔
    (p.1 = -1 ∧ p.2.1 = 1 / 10 ∧ p.2.2 ∈ Icc (1 / 2) 1) ∨
      (∃ t ∈ Icc (0 : ℝ) 1, p = (t, 1, 1)) ∨ (p.1 = 1 ∧ p.2.1 = 1 ∧ p.2.2 ∈ Icc 0 1) ∨
      ∃ t ≥ (0 : ℝ), p = (10 + t, 2, 1) := by
  obtain ⟨h0, -⟩ := sheet_P₁_tenth
  simp only [setX, singularOrbitSet, h0, mem_union, mem_iUnion, mem_image, Nat.lt_one_iff,
    exists_prop, exists_eq_left, arcS, arcI, arcτ, Nat.cast_zero, Nat.cast_one, mul_zero,
    zero_add, mul_one, add_zero, mem_Ici]
  constructor
  · rintro (((h | ⟨t, ht, rfl⟩) | h) | ⟨t, ht, rfl⟩)
    · obtain ⟨h1, h2, h3⟩ := mem_segment_vertical h
      rw [segment_eq_Icc (by norm_num)] at h3
      exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
    · obtain ⟨h1, h2, h3⟩ := mem_segment_vertical h
      rw [segment_eq_Icc (by norm_num)] at h3
      exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t, ht, by norm_num⟩))
  · rintro (⟨h1, h2, h3⟩ | ⟨t, ht, rfl⟩ | ⟨h1, h2, h3⟩ | ⟨t, ht, rfl⟩)
    · obtain ⟨S, I, x⟩ := p
      simp only at h1 h2 h3
      subst h1 h2
      exact Or.inl (Or.inl (Or.inl (vertical_mem_segment
        (by rw [segment_eq_Icc (by norm_num)]; exact h3))))
    · exact Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))
    · obtain ⟨S, I, x⟩ := p
      simp only at h1 h2 h3
      subst h1 h2
      exact Or.inl (Or.inr (vertical_mem_segment
        (by rw [segment_eq_Icc (by norm_num)]; exact h3)))
    · exact Or.inr ⟨t, ht, by norm_num⟩

/-- The first fast jump runs from `x₀ = 1/2` up to the first sheet `x = 1`. -/
example : ((-1 : ℝ), (1 / 10 : ℝ), (3 / 4 : ℝ)) ∈ setX ∧
    ((-1 : ℝ), (1 / 10 : ℝ), (1 / 4 : ℝ)) ∉ setX := by
  simp only [mem_setX, mem_Icc, Prod.mk.injEq]
  norm_num

/-- The first slow arc ends at its exit time `τ 0 = 1`. -/
example : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ setX ∧ ((2 : ℝ), (1 : ℝ), (1 : ℝ)) ∉ setX := by
  simp only [mem_setX, mem_Icc, Prod.mk.injEq]
  norm_num

/-- The fast jump at the exit point `(1, 1)` crosses `0 ≤ x ≤ 1`. -/
example : ((1 : ℝ), (1 : ℝ), (1 / 2 : ℝ)) ∈ setX ∧ ((1 / 2 : ℝ), (1 : ℝ), (1 / 2 : ℝ)) ∉ setX := by
  simp only [mem_setX, mem_Icc, Prod.mk.injEq]
  norm_num

/-- The final arc lies on `x = 1` for all `t ≥ 0`, and the set contains no arc or jump of index
`n = 1` (arc `1` would lie on `x = sheet P₁ (1/10) 1 = 0`, its jump at `S = 12`). -/
example : ((10 : ℝ), (2 : ℝ), (1 : ℝ)) ∈ setX ∧ ((13 : ℝ), (2 : ℝ), (1 : ℝ)) ∈ setX ∧
    ((10 : ℝ), (2 : ℝ), (0 : ℝ)) ∉ setX ∧ ((12 : ℝ), (2 : ℝ), (1 / 2 : ℝ)) ∉ setX := by
  simp only [mem_setX, mem_Icc, Prod.mk.injEq]
  norm_num
  exact ⟨3, by norm_num, by norm_num⟩

/-! ### Non-degenerate parameters and solutions

`P₂` keeps the rates of `P₁` but takes `ma = 3`, so `ma ≠ γ` and `mn - ma = 4 ≠ βn`. `Ph`
(`βn = 1`, `βa = 3`, `γ = 0`) has explicit solutions with moving `S` and `I` on the sheet `x = 1`
(`S + I = 0`, `S = -1/(1 + t)`), and with `S = 0`, `I ≡ 1/5` and a logistic `x` off the sheets. -/

/-- **Admissible parameters with `ma ≠ γ`.** `βn = 5`, `βa = 3/2`, `γ = 2`, `mn = 7`, `ma = 3`,
`k = 3/4`, so `I_c = 3/16`. -/
noncomputable def P₂ : Params := ⟨5, 3 / 2, 2, 7, 3, 3 / 4⟩

/-- `P₂` is admissible. -/
example : P₂.Admissible := by
  constructor <;> norm_num [P₂]

/-- `k = mn - ma = 4` violates only `k / (mn - ma) < 1`, with `mn - γ = 5` and `βn = 5`. -/
example : ¬ (⟨5, 3 / 2, 2, 7, 3, 4⟩ : Params).Admissible := fun h => by
  have := h.k_div_lt_one
  norm_num at this

/-- Threshold and payoffs of `P₂` at `I = 1/5`: `I_c = 3/16`, `p_a = -3/4 - 3/5 = -27/20`, gap
`3/4 - 4/5 = -1/20`. -/
example : threshold P₂ = 3 / 16 ∧ payoffAltered P₂ (1 / 5) = -27 / 20 ∧
    payoffGap P₂ (1 / 5) = -1 / 20 := by
  norm_num [threshold, payoffAltered, payoffGap, P₂]

/-- **Test parameters with moving explicit solutions.** `βn = 1`, `βa = 3`, `γ = 0`. -/
noncomputable def Ph : Params := ⟨1, 3, 0, 7, 2, 3 / 4⟩

/-- **Derivative of `1/(1 + c t)`.** -/
theorem hasDerivAt_inv_one_add {c t : ℝ} (h : 1 + c * t ≠ 0) :
    HasDerivAt (fun t => (1 + c * t)⁻¹) (-c / (1 + c * t) ^ 2) t := by
  have h1 : HasDerivAt (fun t => 1 + c * t) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add 1
  exact h1.inv h

/-- **Moving explicit solution of Eqs. (7)–(9).** For `Ph` on the sheet `x ≡ 1`,
`S = -1/(1 + t)` and `I = 1/(1 + t)` solve `S′ = -βn S I` and `I′ = βn S I - γ I`. -/
example : IsSolution Ph 6 (fun t => -(1 + 1 * t)⁻¹) (fun t => (1 + 1 * t)⁻¹) (fun _ => 1) where
  hasDerivAt_susceptible t ht :=
    (hasDerivAt_inv_one_add (c := 1) (by positivity)).neg.congr_deriv (by
      simp only [susceptibleRate, transmission_one, Ph]
      field_simp)
  hasDerivAt_infected t ht :=
    (hasDerivAt_inv_one_add (c := 1) (by positivity)).congr_deriv (by
      simp only [infectedRate, transmission_one, Ph, zero_mul, sub_zero]
      field_simp)
  hasDerivAt_behavior t _ := by simpa [behaviorRate] using hasDerivAt_const t (1 : ℝ)

/-- **Moving explicit solution of the fast system with `ε = 1/2`.** For `Ph` on `x ≡ 1`,
`S = -1/(1 + τ/2)` and `I = 1/(1 + τ/2)`. -/
example : IsFastSolution Ph (1 / 2) (fun τ => -(1 + 1 / 2 * τ)⁻¹) (fun τ => (1 + 1 / 2 * τ)⁻¹)
    (fun _ => 1) where
  hasDerivAt_susceptible τ hτ :=
    (hasDerivAt_inv_one_add (c := 1 / 2) (by positivity)).neg.congr_deriv (by
      simp only [susceptibleRate, transmission_one, Ph]
      field_simp)
  hasDerivAt_infected τ hτ :=
    (hasDerivAt_inv_one_add (c := 1 / 2) (by positivity)).congr_deriv (by
      simp only [infectedRate, transmission_one, Ph, zero_mul, sub_zero]
      field_simp)
  hasDerivAt_behavior τ _ := by simpa [fastBehaviorRate] using hasDerivAt_const τ (1 : ℝ)

/-- **Behavior off the sheets with infectives, Eqs. (7)–(9).** For `Ph` with `S ≡ 0`,
`I ≡ 1/5` and `ρ = 6`, `x` follows the logistic curve with rate
`(βa - βn) I + ρ (k - (mn - ma) I) = 2/5 - 3/2 = -11/10`. -/
example : IsSolution Ph 6 (fun _ => 0) (fun _ => 1 / 5) (logistic (-11 / 10) 1 (1 / 4)) where
  hasDerivAt_susceptible t _ := by simpa [susceptibleRate] using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_infected t _ := by simpa [infectedRate, Ph] using hasDerivAt_const t (1 / 5 : ℝ)
  hasDerivAt_behavior t _ := (hasDerivAt_logistic_one (by norm_num) (by norm_num) t).congr_deriv
    (by simp only [behaviorRate, payoffGap, Ph]; ring)

/-- **Behavior off the sheets in the fast system, `ε = 1/7`.** For `Ph` with `S ≡ 0`,
`I ≡ 1/5`, `x` follows the logistic curve with rate
`ε (βa - βn) I + (k - (mn - ma) I) = 2/35 - 1/4 = -27/140`. -/
example : IsFastSolution Ph (1 / 7) (fun _ => 0) (fun _ => 1 / 5)
    (logistic (-27 / 140) 1 (1 / 4)) where
  hasDerivAt_susceptible τ _ := by simpa [susceptibleRate] using hasDerivAt_const τ (0 : ℝ)
  hasDerivAt_infected τ _ := by simpa [infectedRate, Ph] using hasDerivAt_const τ (1 / 5 : ℝ)
  hasDerivAt_behavior τ _ := (hasDerivAt_logistic_one (by norm_num) (by norm_num) τ).congr_deriv
    (by simp only [fastBehaviorRate, payoffGap, Ph]; ring)

/-- **A slow-limit solution on the switching plane.** For `P₁` with `γ = 0` the constant state
`(0, I_c, 1/2)` solves Eqs. (16)–(18): `x = 1/2` lies on neither sheet, and Eq. (18) holds because
`k - (mn - ma) I_c = 0`. -/
example : IsSlowLimitSolution ⟨5, 3 / 2, 0, 7, 2, 3 / 4⟩ (fun _ => 0) (fun _ => 3 / 20)
    (fun _ => 1 / 2) where
  hasDerivAt_susceptible t _ := by simpa [susceptibleRate] using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_infected t _ := by simpa [infectedRate] using hasDerivAt_const t (3 / 20 : ℝ)
  constraint t _ := by norm_num [payoffGap]

/-! ### A singular orbit along which `S` moves

`Ps` (`βn = 0`, `βa = 1`, `γ = 0`, `mn - ma = (3/4)(e - 1)`, so `I_c = 1/(e - 1)`) has the explicit
slow arc `S = -1/(1 + t)`, `I = 1/(1 + t)` on `x = 0` (`S + I = 0`). Its entry–exit integral
`(3/4) s - (3/4)(e - 1) log (1 + s)` first vanishes at `s = e - 1`, where `S = -1/e ≠ S₀ = -1`. -/

/-- **Test parameters with a moving slow arc on `x = 0`.** `βn = 0`, `βa = 1`, `γ = 0`,
`mn = 2 + (3/4)(e - 1)`, `ma = 2`, `k = 3/4`. -/
noncomputable def Ps : Params := ⟨0, 1, 0, 2 + 3 / 4 * (exp 1 - 1), 2, 3 / 4⟩

/-- **Entry–exit integral along the moving arc.** For `s ≥ 0`, along `I(t) = 1/(1 + t)` the
entry–exit integral of `Ps` is `(3/4) s - (3/4)(e - 1) log (1 + s)`. -/
theorem entryExitAltered_Ps {s : ℝ} (hs : 0 ≤ s) :
    entryExitAltered Ps (fun t => (1 + 1 * t)⁻¹) s =
      3 / 4 * s - 3 / 4 * (exp 1 - 1) * Real.log (1 + s) := by
  have h : ∀ t ∈ uIcc 0 s, HasDerivAt
      (fun t => 3 / 4 * t - 3 / 4 * (exp 1 - 1) * Real.log (1 + t))
      (payoffGap Ps ((1 + 1 * t)⁻¹)) t := by
    intro t ht
    rw [uIcc_of_le hs] at ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have := ((hasDerivAt_id' t).const_mul (3 / 4)).sub
      ((((hasDerivAt_id' t).const_add 1).log h1).const_mul (3 / 4 * (exp 1 - 1)))
    convert this using 1
    simp only [payoffGap, Ps]
    field_simp
    ring
  have hc : ContinuousOn (fun t => payoffGap Ps ((1 + 1 * t)⁻¹)) (uIcc 0 s) := by
    rw [uIcc_of_le hs]
    unfold payoffGap
    exact continuousOn_const.sub (continuousOn_const.mul
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀ fun t ht =>
        ne_of_gt (by have h := ht.1; dsimp; linarith)))
  rw [entryExitAltered, intervalIntegral.integral_eq_sub_of_hasDerivAt h hc.intervalIntegrable]
  simp

/-- **`e - 1` is the exit time of the moving arc.** The entry–exit integral vanishes at
`s = e - 1` and is negative on `(0, e - 1)`, since `log (1 + s) > s / (e - 1)` there by strict
concavity of `log`. -/
theorem isExitTime_Ps : IsExitTime Ps (fun t => (1 + 1 * t)⁻¹) (exp 1 - 1) := by
  have he : 1 < exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  refine ⟨by linarith, ?_, fun s hs => ?_⟩
  · rw [entryExitAltered_Ps (by linarith), add_sub_cancel, Real.log_exp]
    ring
  · rw [entryExitAltered_Ps hs.1.le]
    set b := s / (exp 1 - 1) with hb
    have hb0 : 0 < b := div_pos hs.1 (by linarith)
    have hb1 : b < 1 := (div_lt_one (by linarith)).2 hs.2
    have hne : (1 : ℝ) ≠ exp 1 := ne_of_lt (by linarith)
    have hlog := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 one_pos) (mem_Ioi.2 (exp_pos 1)) hne
      (sub_pos.2 hb1) hb0 (by ring)
    have hx : (1 - b) • (1 : ℝ) + b • exp 1 = 1 + s := by
      simp only [smul_eq_mul, hb]
      field_simp
      ring
    rw [hx, smul_eq_mul, smul_eq_mul, Real.log_one, Real.log_exp] at hlog
    have hbs : (exp 1 - 1) * b = s := by
      rw [hb]
      field_simp
    have : 3 / 4 * s < 3 / 4 * (exp 1 - 1) * Real.log (1 + s) := by nlinarith
    linarith

/-- **A singular orbit along which `S` moves.** For `Ps` from `(S₀, I₀) = (-1, 1)`
(`I₀ > I_c = 1/(e - 1)`), the first arc `(-1/(1 + t), 1/(1 + t))` lies on `x = 0` up to its exit
time `e - 1`; the final arc on `x = 1` starts at the exit point `(-1/e, 1/e)`, not at `S₀ = -1`, and
is constant (`βn = γ = 0`) with `k - (mn - ma)/e = 3/(4e) > 0`. -/
example : IsSingularOrbit Ps (-1) 1 1
    (fun j => if j = 0 then fun t => -(1 + 1 * t)⁻¹ else fun _ => -(exp 1)⁻¹)
    (fun j => if j = 0 then fun t => (1 + 1 * t)⁻¹ else fun _ => (exp 1)⁻¹)
    (fun _ => exp 1 - 1) := by
  have he : 1 < exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hth : threshold Ps = (exp 1 - 1)⁻¹ := by
    simp only [threshold, Ps]
    field_simp
    ring
  have h0 : sheet Ps 1 0 = 0 := by
    have : ¬ (1 : ℝ) < (exp 1 - 1)⁻¹ := not_lt.2 ((inv_le_one₀ (by linarith)).2 he.le)
    simp [sheet, hth, this]
  have h1 : sheet Ps 1 1 = 1 := by
    have : ¬ (1 : ℝ) < (exp 1 - 1)⁻¹ := not_lt.2 ((inv_le_one₀ (by linarith)).2 he.le)
    simp [sheet, hth, this]
  refine ⟨fun j hj => ?_, ⟨by simp, by simp⟩, fun j hj => ?_, fun j hj => ?_, h1, fun s hs => ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · simp only [↓reduceIte, h0]
      exact
        { hasDerivAt_susceptible := fun t ht =>
            (hasDerivAt_inv_one_add (c := 1) (by positivity)).neg.congr_deriv (by
              simp only [susceptibleRate, transmission_zero, Ps]
              field_simp)
          hasDerivAt_infected := fun t ht =>
            (hasDerivAt_inv_one_add (c := 1) (by positivity)).congr_deriv (by
              simp only [infectedRate, transmission_zero, Ps, zero_mul, sub_zero]
              field_simp)
          constraint := fun t _ => by simp }
    · simp only [one_ne_zero, ↓reduceIte, h1]
      exact
        { hasDerivAt_susceptible := fun t _ => by
            simpa [susceptibleRate, Ps] using hasDerivAt_const t (-(exp 1)⁻¹)
          hasDerivAt_infected := fun t _ => by
            simpa [infectedRate, Ps] using hasDerivAt_const t (exp 1)⁻¹
          constraint := fun t _ => by simp }
  · obtain rfl := Nat.lt_one_iff.1 hj
    simpa using isExitTime_Ps
  · obtain rfl := Nat.lt_one_iff.1 hj
    simp only [zero_add, one_ne_zero, ↓reduceIte, one_mul, add_sub_cancel, and_self]
  · simp only [one_ne_zero, ↓reduceIte]
    refine (entryExitAltered_pos continuous_const (fun t _ => ?_) hs).ne'
    simp only [payoffGap, Ps]
    have hpos := exp_pos 1
    field_simp
    nlinarith

end DomainsTest.Biology.Epidemiology.PolettiImitationEntryExit
