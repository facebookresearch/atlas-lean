/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.Order.Basic

/-!
# Fronts of virus spread with a bell-shaped immune response

The normalized viral concentration `v(x, t) ≥ 0` on the line obeys
`∂ₜ v = ∂ₓₓ v + F(v)` with `F(v) = v (1 - v - f(v))`, where the immune elimination `f ≥ 0` is a
`C²` function that rises and then falls with the viral load. Suppose `F` has the zeros
`0 < v₁ < v₂ < v₃` with `F > 0` on `(0, v₁)`, `F < 0` on `(v₁, v₂)` and `F > 0` on `(v₂, v₃)`, so
`0` and `v₂` are unstable and `v₁` (low-level infection) and `v₃` (high-level infection) are
stable (for `v₃`, given `F < 0` just above it). A travelling wave `v = w (x - c t)` solves
`w'' + c w' + F(w) = 0`.

This module records the results of Bocharov, Meyerhans, Bessonov, Trofimchuk and Volpert on the
model without delay:

* **low-level (monostable) fronts** from `v₁` to `0` exist exactly for `c ≥ c₀ = 2 √(1 - f(0))`
  when `f' ≥ 0` on `[0, v₁]`;
* **high-level (bistable) fronts** from `v₃` to `v₁` exist for exactly one speed `c₁`, given by
  `c₁ ∫ w'² = ∫_{v₁}^{v₃} F`, so `c₁ > 0` if and only if `∫_{v₁}^{v₃} F > 0`, which is the
  explicit inequality `∫_{v₁}^{v₃} v f(v) dv < (v₃² - v₁²) / 2 - (v₃³ - v₁³) / 3`;
* **single fronts from `v₃` to `0`** exist only if `c₀ < c₁`, and then for all speeds in a
  nonempty interval `[c*, c₁)` with `c₀ ≤ c* < c₁`;
* **regimes for step initial data** `v(x, 0) = v*` for `x < 0` and `0` for `x ≥ 0`: for
  `0 < v* < v₂` the infection spreads at speed `c₀` to the level `v₁`; for `v* > v₂` and
  `c₁ > c₀` a single high-level front spreads; for `v* > v₂`, `∫_{v₁}^{v₃} F > 0` and
  `c₁ ≤ c₀` a low-level front moving at `c₀` is followed by a slower front at `c₁` that raises
  the load to `v₃` (all with `f' ≥ 0` on `[0, v₁]`; the two high-dose regimes also with
  `F < 0` on `(v₃, ∞)`, the source's four zeros).

Source: G. Bocharov, A. Meyerhans, N. Bessonov, S. Trofimchuk and V. Volpert, "Spatiotemporal
Dynamics of Virus Infection Spreading in Tissues", PLoS ONE 11 (2016), e0168576,
https://doi.org/10.1371/journal.pone.0168576: the model (3), the zeros of `F` (6), the waves
(5), (7)–(9), the convergence statements (10)–(12), the speed formula (14), the positivity
condition (15) and the regimes of spatiotemporal propagation. The source takes the convergence
results from the theory of Volpert, Volpert and Volpert (*Traveling Wave Solutions of Parabolic
Systems*, AMS 1994) and does not prove them for this model.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.VirusSpreadFrontsImmuneResponseWanted

open Filter Topology Set MeasureTheory

/-- The reaction term `F(v) = v (1 - v - f(v))` of the virus-spread equation with immune elimination
`f`. -/
def reaction (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  v * (1 - v - f v)

/-- The immune elimination `f` is a `C²` function, non-negative on the non-negative viral loads, and
the reaction term `F` has the zeros `0 < v₁ < v₂ < v₃` with `F > 0` on `(0, v₁)`, `F < 0` on
`(v₁, v₂)` and `F > 0` on `(v₂, v₃)`. -/
structure HasThreeZeros (f : ℝ → ℝ) (v₁ v₂ v₃ : ℝ) : Prop where
  /-- The immune elimination is `C²`. -/
  contDiff : ContDiff ℝ 2 f
  /-- The immune elimination is non-negative at non-negative viral loads. -/
  nonneg : ∀ v, 0 ≤ v → 0 ≤ f v
  /-- The zeros are ordered and positive. -/
  order : 0 < v₁ ∧ v₁ < v₂ ∧ v₂ < v₃
  /-- `v₁` is a zero of `F`. -/
  zero₁ : reaction f v₁ = 0
  /-- `v₂` is a zero of `F`. -/
  zero₂ : reaction f v₂ = 0
  /-- `v₃` is a zero of `F`. -/
  zero₃ : reaction f v₃ = 0
  /-- `F > 0` on `(0, v₁)`. -/
  pos₁ : ∀ v ∈ Ioo 0 v₁, 0 < reaction f v
  /-- `F < 0` on `(v₁, v₂)`. -/
  neg₂ : ∀ v ∈ Ioo v₁ v₂, reaction f v < 0
  /-- `F > 0` on `(v₂, v₃)`. -/
  pos₃ : ∀ v ∈ Ioo v₂ v₃, 0 < reaction f v

/-- `w` with derivative `w'` is a front of speed `c` for the reaction term `F` from the state `a` at
`-∞` to the state `b` at `+∞`, with values in `[lo, hi]`: it solves `w'' + c w' + F(w) = 0` on the
whole line and tends to `a` at `-∞` and to `b` at `+∞`. -/
def IsFront (F : ℝ → ℝ) (c lo hi a b : ℝ) (w w' : ℝ → ℝ) : Prop :=
  (∀ x, HasDerivAt w (w' x) x ∧ HasDerivAt w' (-c * w' x - F (w x)) x) ∧
  (∀ x, lo ≤ w x ∧ w x ≤ hi) ∧ Tendsto w atBot (𝓝 a) ∧ Tendsto w atTop (𝓝 b)

/-- The speeds of the low-level fronts from `v₁` to `0`, with values in `[0, v₁]`. -/
def lowFrontSpeeds (f : ℝ → ℝ) (v₁ : ℝ) : Set ℝ :=
  {c | ∃ w w' : ℝ → ℝ, IsFront (reaction f) c 0 v₁ v₁ 0 w w'}

/-- The speeds of the high-level fronts from `v₃` to `v₁`, with values in `[v₁, v₃]`. -/
def highFrontSpeeds (f : ℝ → ℝ) (v₁ v₃ : ℝ) : Set ℝ :=
  {c | ∃ w w' : ℝ → ℝ, IsFront (reaction f) c v₁ v₃ v₃ v₁ w w'}

/-- The speeds of the single fronts from `v₃` to `0`, with values in `[0, v₃]`. -/
def singleFrontSpeeds (f : ℝ → ℝ) (v₃ : ℝ) : Set ℝ :=
  {c | ∃ w w' : ℝ → ℝ, IsFront (reaction f) c 0 v₃ v₃ 0 w w'}

/-- The linear speed `c₀ = 2 √(F'(0)) = 2 √(1 - f(0))` of the low-level infection. -/
noncomputable def linearSpeed (f : ℝ → ℝ) : ℝ :=
  2 * Real.sqrt (1 - f 0)

/-- **Low-level (monostable) fronts** (Bocharov et al., "Existence of waves" and "Determination of
wave speeds", (7), (13)). Let `f` and `v₁ < v₂ < v₃` be as in `HasThreeZeros` and suppose `f' ≥ 0`
on `[0, v₁]`, so that `F(w) ≤ F'(0) w` there. Then a front from `v₁` at `-∞` to `0` at `+∞` with
values in `[0, v₁]` exists exactly for the speeds `c ≥ c₀ = 2 √(1 - f(0))`: the set of speeds is
`[c₀, ∞)`, and `c₀` is the minimal speed. The source states existence for `c ≥ c₀` for the minimal
speed `c₀` of the monostable problem and gives `c₀ = 2 √(1 - f(0))` under this condition on `f'`;
without it the minimal speed need not equal the linear speed. -/
theorem_wanted lowFrontSpeeds_eq_Ici {f : ℝ → ℝ} {v₁ v₂ v₃ : ℝ} (h : HasThreeZeros f v₁ v₂ v₃)
    (hf : ∀ v ∈ Icc 0 v₁, 0 ≤ deriv f v) :
    lowFrontSpeeds f v₁ = Ici (linearSpeed f)

/-- **High-level (bistable) fronts** (Bocharov et al., (8) and (14)). Let `f` and `v₁ < v₂ < v₃` be
as in `HasThreeZeros`. Fronts from `v₃` at `-∞` to `v₁` at `+∞` with values in `[v₁, v₃]` exist for
exactly one speed `c₁`, and for every such front `w` the square `w'²` is integrable and
`c₁ ∫ w'² = ∫_{v₁}^{v₃} F`. -/
theorem_wanted highFrontSpeeds_eq_singleton {f : ℝ → ℝ} {v₁ v₂ v₃ : ℝ}
    (h : HasThreeZeros f v₁ v₂ v₃) :
    ∃ c₁ : ℝ, highFrontSpeeds f v₁ v₃ = {c₁} ∧
      ∀ w w' : ℝ → ℝ, IsFront (reaction f) c₁ v₁ v₃ v₃ v₁ w w' →
        Integrable (fun x => w' x ^ 2) ∧
          c₁ * ∫ x, w' x ^ 2 = ∫ v in v₁..v₃, reaction f v

/-- **Positivity of the high-level speed** (Bocharov et al., (14) and (15)). With `f` and
`v₁ < v₂ < v₃` as in `HasThreeZeros` and `c₁` the speed of the high-level fronts, `c₁ > 0` if and
only if `∫_{v₁}^{v₃} F > 0`, and this holds if and only if
`∫_{v₁}^{v₃} v f(v) dv < (v₃² - v₁²) / 2 - (v₃³ - v₁³) / 3`. -/
theorem_wanted highFrontSpeed_pos_iff {f : ℝ → ℝ} {v₁ v₂ v₃ c₁ : ℝ}
    (h : HasThreeZeros f v₁ v₂ v₃) (hc₁ : c₁ ∈ highFrontSpeeds f v₁ v₃) :
    (0 < c₁ ↔ 0 < ∫ v in v₁..v₃, reaction f v) ∧
      ((0 < ∫ v in v₁..v₃, reaction f v) ↔
        ∫ v in v₁..v₃, v * f v < (v₃ ^ 2 - v₁ ^ 2) / 2 - (v₃ ^ 3 - v₁ ^ 3) / 3)

/-- **Single fronts from `v₃` to `0`** (Bocharov et al., "Existence of waves", (9)). Let `f` and
`v₁ < v₂ < v₃` be as in `HasThreeZeros`, suppose `f' ≥ 0` on `[0, v₁]` and let `c₁` be the speed of
the high-level fronts. If a front from `v₃` at `-∞` to `0` at `+∞` with values in `[0, v₃]` exists,
then `c₀ < c₁`; if `c₀ < c₁`, such fronts exist for every speed in a nonempty interval `[c*, c₁)`
with `c₀ ≤ c* < c₁`. The source states this with `c₀` the minimal speed of the low-level fronts;
`f' ≥ 0` on `[0, v₁]`, which the source assumes in (13), makes that speed `2 √(1 - f(0))`
(`lowFrontSpeeds_eq_Ici`). -/
theorem_wanted singleFront_exists_iff {f : ℝ → ℝ} {v₁ v₂ v₃ c₁ : ℝ}
    (h : HasThreeZeros f v₁ v₂ v₃) (hf : ∀ v ∈ Icc 0 v₁, 0 ≤ deriv f v)
    (hc₁ : c₁ ∈ highFrontSpeeds f v₁ v₃) :
    ((singleFrontSpeeds f v₃).Nonempty → linearSpeed f < c₁) ∧
      (linearSpeed f < c₁ → ∃ cStar : ℝ, linearSpeed f ≤ cStar ∧ cStar < c₁ ∧
        Ico cStar c₁ ⊆ singleFrontSpeeds f v₃)

/-- `u` is a bounded classical solution of `∂ₜ u = ∂ₓₓ u + F(u)` for `t > 0` on the whole line with
the step initial datum `vStar` on `x < 0` and `0` on `x > 0`: `u` is bounded on `t ≥ 0`; for `t > 0`
it is continuous, differentiable in `t` with continuous `∂ₜ u`, twice differentiable in `x` with
continuous `∂ₓₓ u`, and satisfies the equation; and `u (t, x)` tends to the datum as `t → 0⁺` at
every `x ≠ 0`. -/
structure IsStepSolution (F : ℝ → ℝ) (vStar : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- The solution is bounded. -/
  bounded : ∃ M : ℝ, ∀ t, 0 ≤ t → ∀ x, |u t x| ≤ M
  /-- The solution is continuous for `t > 0`. -/
  cont : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ)
  /-- The time derivative exists for `t > 0`. -/
  diff_t : ∀ t, 0 < t → ∀ x, DifferentiableAt ℝ (fun s => u s x) t
  /-- The time derivative is continuous for `t > 0`. -/
  cont_t : ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => u s p.2) p.1) (Ioi 0 ×ˢ univ)
  /-- The first space derivative exists for `t > 0`. -/
  diff_x : ∀ t, 0 < t → ∀ x, DifferentiableAt ℝ (u t) x
  /-- The second space derivative exists for `t > 0`. -/
  diff_xx : ∀ t, 0 < t → ∀ x, DifferentiableAt ℝ (deriv (u t)) x
  /-- The second space derivative is continuous for `t > 0`. -/
  cont_xx : ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (u p.1)) p.2) (Ioi 0 ×ˢ univ)
  /-- The equation `∂ₜ u = ∂ₓₓ u + F(u)` for `t > 0`. -/
  eqn : ∀ t, 0 < t → ∀ x,
    deriv (fun s => u s x) t = deriv (deriv (u t)) x + F (u t x)
  /-- The initial datum on `x < 0`. -/
  init_left : ∀ x, x < 0 → Tendsto (fun t => u t x) (𝓝[>] 0) (𝓝 vStar)
  /-- The initial datum on `x > 0`. -/
  init_right : ∀ x, 0 < x → Tendsto (fun t => u t x) (𝓝[>] 0) (𝓝 0)

/-- **Low dose: the infection spreads at speed `c₀` to the level `v₁`** (Bocharov et al., "Low dose
infection", (10)). Let `f` and `v₁ < v₂ < v₃` be as in `HasThreeZeros` with `f' ≥ 0` on `[0, v₁]`,
and `0 < v* < v₂`. Then every bounded classical solution `u` with the step datum `v*` on `x < 0` and
`0` on `x > 0` spreads at speed `c₀` to the level `v₁`: for all `ε, δ > 0` and all large `t`,
`|u (t, x) - v₁| ≤ δ` for `x ≤ (c₀ - ε) t` and `|u (t, x)| ≤ δ` for `x ≥ (c₀ + ε) t`. The source
states the stronger convergence of the solution to the wave of minimal speed in shape and speed and
takes it from Volpert–Volpert–Volpert. The source states this with `c₀` the minimal speed of the
low-level fronts; `f' ≥ 0` on `[0, v₁]`, which the source assumes in (13), makes that speed
`2 √(1 - f(0))` (`lowFrontSpeeds_eq_Ici`). -/
theorem_wanted lowDose_spreadsAt_linearSpeed {f : ℝ → ℝ} {v₁ v₂ v₃ vStar : ℝ}
    (h : HasThreeZeros f v₁ v₂ v₃) (hf : ∀ v ∈ Icc 0 v₁, 0 ≤ deriv f v)
    (hvStar : vStar ∈ Ioo 0 v₂) {u : ℝ → ℝ → ℝ} (hu : IsStepSolution (reaction f) vStar u) :
    ∀ ε > 0, ∀ δ > 0, ∃ T : ℝ, ∀ t, T ≤ t →
      (∀ x, x ≤ (linearSpeed f - ε) * t → |u t x - v₁| ≤ δ) ∧
      (∀ x, (linearSpeed f + ε) * t ≤ x → |u t x| ≤ δ)

/-- **High dose, `c₁ > c₀`: a single high-level front spreads** (Bocharov et al., "High dose
infection", (9)). Let `f` and `v₁ < v₂ < v₃` be as in `HasThreeZeros` with `f' ≥ 0` on `[0, v₁]` and
`F < 0` on `(v₃, ∞)` (the source gives `F` exactly the four zeros `0, v₁, v₂, v₃`), let `c₁` be the
speed of the high-level fronts and suppose `c₀ < c₁` and `v* > v₂`. Then for every bounded classical
solution `u` with the step datum `v*` on `x < 0` and `0` on `x > 0` there is a speed `c ∈ [c₀, c₁)`
of a front from `v₃` to `0` such that `u` spreads at speed `c` from `v₃` to `0`: for all `ε, δ > 0`
and all large `t`, `|u (t, x) - v₃| ≤ δ` for `x ≤ (c - ε) t` and `|u (t, x)| ≤ δ` for
`x ≥ (c + ε) t`. The source identifies `c` as the minimal speed `c*` of the fronts from `v₃` to `0`;
the page does not name this speed. The source states this with `c₀` the minimal speed of the
low-level fronts; `f' ≥ 0` on `[0, v₁]`, which the source assumes in (13), makes that speed
`2 √(1 - f(0))` (`lowFrontSpeeds_eq_Ici`). -/
theorem_wanted highDose_singleFront {f : ℝ → ℝ} {v₁ v₂ v₃ c₁ vStar : ℝ}
    (h : HasThreeZeros f v₁ v₂ v₃) (hf : ∀ v ∈ Icc 0 v₁, 0 ≤ deriv f v)
    (hfar : ∀ v, v₃ < v → reaction f v < 0) (hc₁ : c₁ ∈ highFrontSpeeds f v₁ v₃)
    (hc : linearSpeed f < c₁) (hvStar : v₂ < vStar) {u : ℝ → ℝ → ℝ}
    (hu : IsStepSolution (reaction f) vStar u) :
    ∃ c : ℝ, c ∈ singleFrontSpeeds f v₃ ∧ linearSpeed f ≤ c ∧ c < c₁ ∧
      ∀ ε > 0, ∀ δ > 0, ∃ T : ℝ, ∀ t, T ≤ t →
        (∀ x, x ≤ (c - ε) * t → |u t x - v₃| ≤ δ) ∧
        (∀ x, (c + ε) * t ≤ x → |u t x| ≤ δ)

/-- **High dose, `c₁ ≤ c₀`: two consecutive fronts** (Bocharov et al., "Two step propagation",
(11)–(12)). Let `f` and `v₁ < v₂ < v₃` be as in `HasThreeZeros` with `f' ≥ 0` on `[0, v₁]` and
`F < 0` on `(v₃, ∞)`, let `c₁` be the speed of the high-level fronts, and suppose `v* > v₂`,
`∫_{v₁}^{v₃} F > 0` and `c₁ ≤ c₀`. Then every bounded classical solution `u` with the step datum
`v*` on `x < 0` and `0` on `x > 0` is a low-level front followed by a high-level front that is not
faster (`c₁ ≤ c₀`; when `c₁ = c₀` the middle zone is empty): for all `ε, δ > 0` and all large `t`,
`|u (t, x) - v₃| ≤ δ` for `x ≤ (c₁ - ε) t`, `|u (t, x) - v₁| ≤ δ` for `(c₁ + ε) t ≤ x ≤ (c₀ - ε) t`
and `|u (t, x)| ≤ δ` for `x ≥ (c₀ + ε) t`. The page's condition `∫_{v₁}^{v₃} F > 0` (so `c₁ > 0` and
the high-level front advances) is kept as `_hI`; the source's convergence (11)–(12) assumes only
`c₁ ≤ c₀`. The source states this with `c₀` the minimal speed of the low-level fronts; `f' ≥ 0` on
`[0, v₁]`, which the source assumes in (13), makes that speed `2 √(1 - f(0))`
(`lowFrontSpeeds_eq_Ici`). -/
theorem_wanted highDose_twoFronts {f : ℝ → ℝ} {v₁ v₂ v₃ c₁ vStar : ℝ}
    (h : HasThreeZeros f v₁ v₂ v₃) (hf : ∀ v ∈ Icc 0 v₁, 0 ≤ deriv f v)
    (hfar : ∀ v, v₃ < v → reaction f v < 0) (hc₁ : c₁ ∈ highFrontSpeeds f v₁ v₃)
    (_hI : 0 < ∫ v in v₁..v₃, reaction f v) (hc : c₁ ≤ linearSpeed f) (hvStar : v₂ < vStar)
    {u : ℝ → ℝ → ℝ} (hu : IsStepSolution (reaction f) vStar u) :
    ∀ ε > 0, ∀ δ > 0, ∃ T : ℝ, ∀ t, T ≤ t →
      (∀ x, x ≤ (c₁ - ε) * t → |u t x - v₃| ≤ δ) ∧
      (∀ x, (c₁ + ε) * t ≤ x → x ≤ (linearSpeed f - ε) * t → |u t x - v₁| ≤ δ) ∧
      (∀ x, (linearSpeed f + ε) * t ≤ x → |u t x| ≤ δ)

end WantedExt.Biology.Epidemiology.VirusSpreadFrontsImmuneResponseWanted
