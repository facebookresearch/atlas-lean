/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import MathlibExt.Analysis.ODE.ThresholdBarrier

/-!
# Instantaneous feedback control of a socially structured SIR model

Individuals carry a social feature `a ∈ Λ` (for example age), where `(Λ, μ)` is a measure space
of features. The densities `s(a, t)`, `i(a, t)`, `r(a, t)` of susceptible, infected and recovered
individuals evolve under a contact-reduction control `u(a, a_*, t)` by

  `∂ₜ s = -s(a, t) ∫_Λ (β(a, a_*) - u(a, a_*, t)) i(a_*, t) da_*`,
  `∂ₜ i = -∂ₜ s - γ(a) i`,   `∂ₜ r = γ(a) i`,

with interaction kernel `β` and recovery rate `γ` (`IsSolution`). With a perception function `ψ`
of the infected total `I(t) = ∫_Λ i(a, t) da` (`totalInfected`), the short-horizon problem on
`[t, t + h]` minimizes `J_h(u) = ψ(I(t + h)) + (1/2) ∫_{Λ²} ν |u|²` (`shortHorizonCost`) subject to
the explicit Euler step of the model (`eulerSusceptible`, `eulerInfected`,
`eulerTotalInfected`). Rescaling the penalty as `ν = h κ` and letting `h → 0` gives the
feedback-controlled model (`IsFeedbackSolution`) with the instantaneous control
`u = s(a, t) i(a_*, t) ψ'(I(t)) / κ(a, a_*, t)` (`feedbackControl`).

## Conventions

The feature measure `μ` is finite where integrals of bounded functions are needed, and the
short-horizon data (densities, rates, kernels, penalties, controls) are measurable and bounded;
the step results state these hypotheses. Kernels and controls are functions `Λ → Λ → ℝ`, and
`Measurable (uncurry β)` is measurability on `Λ × Λ`. Integrals of non-integrable functions are
`0` and `x / 0 = 0`, as in Mathlib; every statement that needs integrability or a nonzero
denominator assumes it. Solutions have derivatives in the sense of `HasDerivAt` at every
`t ≥ 0`. The perception function `ψ` is any real function; its derivative is `deriv ψ`.

## Main results

* Item 1 (short-horizon optimal control). `eulerTotalInfected_eq`: the display for `I(t + h)`;
  `eulerTotalInfected_add_mul`: `I(t + h)` is affine in the control;
  `hasDerivAt_shortHorizonCost`: the first variation of `J_h`, for `ψ` differentiable at
  `I(t + h)`; and `isCritical_shortHorizonCost_iff`: for such `ψ`, the first variation vanishes in
  every bounded measurable direction iff `ν u = h s i ψ'(I(t + h))` almost everywhere on `Λ × Λ`.
* Item 2 (feedback limit), for a penalty `κ ≥ κ₀ > 0` and `ψ'` nondecreasing, continuous in
  `existsUnique_stepControl` and continuous at `I(t)` in the limits.
  `existsUnique_stepControl`: for `h ≥ 0` and `ν = h κ` there is exactly one slope
  `c = ψ'(I(t + h))` for the control `s i c / κ` (`stepControl`);
  `tendsto_stepControl_slope`: these slopes tend to `ψ'(I(t))` as `h → 0⁺`;
  `tendsto_eulerSusceptible_div`, `tendsto_eulerInfected_div` and
  `IsFeedbackSolution.tendsto_euler_div`: the Euler quotients tend to the right-hand sides of the
  feedback-controlled model, and to the derivatives of its solutions.
* Item 3 (admissibility). `IsFeedbackSolution.admissible`: if `β ≥ δ > 0`, `κ > 0`, `ψ'` is
  nondecreasing and `δ κ ≥ s₀(a) ī(a_*) ψ'(Ī)` with `ī`, `Ī` bounds of a nonnegative controlled
  solution (for example its peaks) and `ī` integrable, then at every feature with `s₀(a) > 0` the
  effective kernel stays nonnegative and `s(a, ·)` is nonincreasing. The proof first shows
  `s(a, t) ≤ s₀(a)` by a barrier argument
  (`MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici`).
* Item 4 (homogeneous mixing). `homogeneousField_eq_zero_iff`: for `γ ≠ 0` the equilibria of
  `S' = -(β - S I ψ'(I) / κ) S I`, `I' = -S' - γ I` are exactly the states with `I = 0`;
  `IsHomogeneousSolution.not_forall_eq`: no solution keeps `I` at a constant nonzero value on a
  nondegenerate time interval; `isFeedbackSolution_dirac_iff`: this model is the
  feedback-controlled model with one social class.

The full-horizon optimal control problem with its adjoint system (source Eqs. (5)–(8)), the cap
`u ≤ M` of the admissible controls, minimality (rather than stationarity) of the short-horizon
control, and existence of solutions of the feedback-controlled model are not formalized here.

## References

* G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
  compartmental epidemic models*, Journal of Mathematical Biology 82 (2021) 63, sections
  "Optimal control of structured compartmental model" (Eqs. (2), (5)–(8)) and "Feedback
  controlled compartmental models" (Eqs. (9)–(15), Proposition 1).
  https://doi.org/10.1007/s00285-021-01617-y
-/

@[expose] public section

open MeasureTheory Set Filter Real Function
open scoped Topology

namespace Domains.Biology.Epidemiology.SociallyStructuredFeedbackSIR

variable {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)

/-! ### The controlled model -/

/-- **Total infected fraction.** `I(t) = ∫_Λ i(a, t) da`: the integral of the infected density
`i(·, t)` over the space `(Λ, μ)` of social features.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (1). -/
noncomputable def totalInfected (i : Λ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ a, i a t ∂μ

/-- **Socially structured SIR model with contact control.** The densities `s, i, r` of
susceptible, infected and recovered individuals with social feature `a ∈ Λ` solve, at every time
`t ≥ 0`,

`∂ₜ s(a, t) = -s(a, t) ∫_Λ (β(a, a_*) - u(a, a_*, t)) i(a_*, t) da_*`,
`∂ₜ i(a, t) = s(a, t) ∫_Λ (β(a, a_*) - u(a, a_*, t)) i(a_*, t) da_* - γ(a) i(a, t)` and
`∂ₜ r(a, t) = γ(a) i(a, t)`,

with interaction kernel `β`, recovery rate `γ` and contact-reduction control `u` (derivatives in
the sense of `HasDerivAt`, two-sided also at `t = 0`).

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (6). -/
structure IsSolution (β : Λ → Λ → ℝ) (γ : Λ → ℝ) (u : Λ → Λ → ℝ → ℝ) (s i r : Λ → ℝ → ℝ) :
    Prop where
  /-- Susceptibles are infected through the controlled kernel `β - u`. -/
  hasDerivAt_s : ∀ a t, 0 ≤ t →
    HasDerivAt (s a) (-(s a t * ∫ b, (β a b - u a b t) * i b t ∂μ)) t
  /-- Infected gain the new infections and recover at rate `γ`. -/
  hasDerivAt_i : ∀ a t, 0 ≤ t →
    HasDerivAt (i a) (s a t * ∫ b, (β a b - u a b t) * i b t ∂μ - γ a * i a t) t
  /-- Recovered accumulate at rate `γ i`. -/
  hasDerivAt_r : ∀ a t, 0 ≤ t → HasDerivAt (r a) (γ a * i a t) t

/-- **Instantaneous feedback control.** `u(a, a_*, t) = s(a, t) i(a_*, t) ψ'(I(t)) / κ(a, a_*, t)`,
where `ψ` is the perception function of the infected total `I` and `κ` the rescaled penalty:
the control is proportional to the product of the susceptible density at `a` and the infected
density at `a_*`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (13). -/
noncomputable def feedbackControl (ψ : ℝ → ℝ) (κ : Λ → Λ → ℝ → ℝ) (s i : Λ → ℝ → ℝ) (a b : Λ)
    (t : ℝ) : ℝ :=
  s a t * i b t * deriv ψ (totalInfected μ i t) / κ a b t

/-- **Feedback-controlled model.** `(s, i, r)` solves the socially structured model with the
instantaneous feedback control in place of `u`: the effective kernel is
`β(a, a_*) - s(a, t) i(a_*, t) ψ'(I(t)) / κ(a, a_*, t)`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (13). -/
def IsFeedbackSolution (β : Λ → Λ → ℝ) (γ : Λ → ℝ) (κ : Λ → Λ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (s i r : Λ → ℝ → ℝ) : Prop :=
  IsSolution μ β γ (feedbackControl μ ψ κ s i) s i r

/-! ### One step of the short-horizon problem -/

/-- **Explicit Euler step of the susceptibles.** From the state `s, i` at time `t` and a
control `u` on `[t, t + h]`, `s(a, t + h) = s(a) - h s(a) ∫_Λ (β(a, a_*) - u(a, a_*)) i(a_*) da_*`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (10). -/
noncomputable def eulerSusceptible (h : ℝ) (β u : Λ → Λ → ℝ) (s i : Λ → ℝ) (a : Λ) : ℝ :=
  s a - h * s a * ∫ b, (β a b - u a b) * i b ∂μ

/-- **Explicit Euler step of the infected.**
`i(a, t + h) = i(a) + h s(a) ∫_Λ (β(a, a_*) - u(a, a_*)) i(a_*) da_* - h γ(a) i(a)`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (11). -/
noncomputable def eulerInfected (h : ℝ) (β u : Λ → Λ → ℝ) (γ s i : Λ → ℝ) (a : Λ) : ℝ :=
  i a + h * s a * (∫ b, (β a b - u a b) * i b ∂μ) - h * γ a * i a

/-- **Infected total after one step.** `I(t + h) = ∫_Λ i(a, t + h) da`, with `i(·, t + h)` the
explicit Euler step `eulerInfected`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, section "Feedback controlled
compartmental models" (the display after Eq. (11)). -/
noncomputable def eulerTotalInfected (h : ℝ) (β u : Λ → Λ → ℝ) (γ s i : Λ → ℝ) : ℝ :=
  ∫ a, eulerInfected μ h β u γ s i a ∂μ

/-- **Short-horizon cost.** `J_h(u) = ψ(I(t + h)) + (1/2) ∫_{Λ × Λ} ν(a, a_*) |u(a, a_*)|² da da_*`,
with `I(t + h)` given by the explicit Euler step and penalty weight `ν`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (9). -/
noncomputable def shortHorizonCost (ψ : ℝ → ℝ) (ν : Λ → Λ → ℝ) (h : ℝ) (β : Λ → Λ → ℝ)
    (γ s i : Λ → ℝ) (u : Λ → Λ → ℝ) : ℝ :=
  ψ (eulerTotalInfected μ h β u γ s i) + 1 / 2 * ∫ p, ν p.1 p.2 * u p.1 p.2 ^ 2 ∂μ.prod μ

/-- **Feedback control of one step.** `u(a, a_*) = s(a) i(a_*) c / κ(a, a_*)` for a perception
slope `c`: the form of the control given by Eq. (12) with penalty `ν = h κ`, where
`c = ψ'(I(t + h))`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (12) and the rescaling `ν = h κ`
after it. -/
noncomputable def stepControl (κ : Λ → Λ → ℝ) (s i : Λ → ℝ) (c : ℝ) (a b : Λ) : ℝ :=
  s a * i b * c / κ a b

variable {μ}

/-! ### Integrability of bounded measurable data -/

private theorem abs_mul_le' {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

private theorem abs_integral_le' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂ν| ≤ C * ν.real univ := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rwa [Real.norm_eq_abs] at this

private theorem measurable_integral_right' [SFinite μ] {F : Λ → Λ → ℝ}
    (hF : Measurable (uncurry F)) : Measurable fun a => ∫ b, F a b ∂μ :=
  (hF.stronglyMeasurable.integral_prod_right (ν := μ)).measurable

private theorem measurable_section {F : Λ → Λ → ℝ} (hF : Measurable (uncurry F)) (a : Λ) :
    Measurable fun b => F a b :=
  hF.comp measurable_prodMk_left

/-- The inner integral is affine in the control. -/
private theorem integral_sub_add_mul {β u v : Λ → Λ → ℝ} {i : Λ → ℝ} (a : Λ) (ε : ℝ)
    (h1 : Integrable (fun b => (β a b - u a b) * i b) μ)
    (h2 : Integrable (fun b => v a b * i b) μ) :
    ∫ b, (β a b - (u a b + ε * v a b)) * i b ∂μ =
      ∫ b, (β a b - u a b) * i b ∂μ - ε * ∫ b, v a b * i b ∂μ := by
  rw [← integral_const_mul, ← integral_sub h1 (h2.const_mul ε)]
  congr 1; funext b; ring

/-! ### Bounded functions -/

/-- A real function with a uniform bound. -/
private def BddAbs {α : Type*} (f : α → ℝ) : Prop := ∃ C, ∀ x, |f x| ≤ C

private theorem BddAbs.add {α : Type*} {f g : α → ℝ} (hf : BddAbs f) (hg : BddAbs g) :
    BddAbs fun x => f x + g x := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

private theorem BddAbs.sub {α : Type*} {f g : α → ℝ} (hf : BddAbs f) (hg : BddAbs g) :
    BddAbs fun x => f x - g x := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

private theorem BddAbs.mul {α : Type*} {f g : α → ℝ} (hf : BddAbs f) (hg : BddAbs g) :
    BddAbs fun x => f x * g x := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  exact ⟨C * D, fun x => abs_mul_le' (hC x) (hD x)⟩

private theorem bddAbs_const {α : Type*} (c : ℝ) : BddAbs fun _ : α => c := ⟨|c|, fun _ => le_rfl⟩

private theorem BddAbs.comp {α β : Type*} {f : α → ℝ} (hf : BddAbs f) (g : β → α) :
    BddAbs fun x => f (g x) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun x => hC (g x)⟩

omit [MeasurableSpace Λ] in
private theorem bddAbs_uncurry {F : Λ → Λ → ℝ} (hF : ∃ C, ∀ a b, |F a b| ≤ C) :
    BddAbs (uncurry F) := by
  obtain ⟨C, hC⟩ := hF; exact ⟨C, fun p => hC p.1 p.2⟩

private theorem BddAbs.integral [IsFiniteMeasure μ] {F : Λ → Λ → ℝ} (hF : BddAbs (uncurry F)) :
    BddAbs fun a => ∫ b, F a b ∂μ := by
  obtain ⟨C, hC⟩ := hF
  exact ⟨C * μ.real univ, fun a => abs_integral_le' fun b => hC (a, b)⟩

private theorem BddAbs.integrable {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hm : Measurable f) (hf : BddAbs f) : Integrable f ν := by
  obtain ⟨C, hC⟩ := hf; exact integrable_of_abs_le hm hC

/-! ### Item 1: the stationarity condition of the short-horizon problem -/

/-- **Expansion of the infected total after one step.** For bounded measurable data on a finite
feature measure,
`I(t + h) = I(t) + h ∫_Λ (s(a) ∫_Λ (β(a, a_*) - u(a, a_*)) i(a_*) da_* - γ(a) i(a)) da`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, section "Feedback controlled
compartmental models" (the display after Eq. (11)). -/
theorem eulerTotalInfected_eq [IsFiniteMeasure μ] (h : ℝ) {β u : Λ → Λ → ℝ} {γ s i : Λ → ℝ}
    (hs : Measurable s) (hi : Measurable i) (hγ : Measurable γ) (hβ : Measurable (uncurry β))
    (hu : Measurable (uncurry u)) (hsb : ∃ C, ∀ a, |s a| ≤ C) (hib : ∃ C, ∀ a, |i a| ≤ C)
    (hγb : ∃ C, ∀ a, |γ a| ≤ C) (hβb : ∃ C, ∀ a b, |β a b| ≤ C)
    (hub : ∃ C, ∀ a b, |u a b| ≤ C) :
    eulerTotalInfected μ h β u γ s i =
      ∫ a, i a ∂μ + h * ∫ a, (s a * (∫ b, (β a b - u a b) * i b ∂μ) - γ a * i a) ∂μ := by
  have hsb' : BddAbs s := hsb
  have hib' : BddAbs i := hib
  have hγb' : BddAbs γ := hγb
  have hXm : Measurable fun a => ∫ b, (β a b - u a b) * i b ∂μ :=
    measurable_integral_right' (F := fun a b => (β a b - u a b) * i b)
      ((hβ.sub hu).mul (hi.comp measurable_snd))
  have hXb : BddAbs fun a => ∫ b, (β a b - u a b) * i b ∂μ :=
    BddAbs.integral (F := fun a b => (β a b - u a b) * i b)
      (((bddAbs_uncurry hβb).sub (bddAbs_uncurry hub)).mul (hib'.comp Prod.snd))
  have hint : Integrable (fun a => s a * (∫ b, (β a b - u a b) * i b ∂μ) - γ a * i a) μ :=
    BddAbs.integrable ((hs.mul hXm).sub (hγ.mul hi))
      ((hsb'.mul hXb).sub (hγb'.mul hib))
  unfold eulerTotalInfected eulerInfected
  have e : (fun a => i a + h * s a * (∫ b, (β a b - u a b) * i b ∂μ) - h * γ a * i a) =
      fun a => i a + h * (s a * (∫ b, (β a b - u a b) * i b ∂μ) - γ a * i a) := by
    funext a; ring
  rw [e, integral_add (BddAbs.integrable hi hib) (hint.const_mul h), integral_const_mul]

/-- **The infected total is affine in the control.** Perturbing the control `u` in the
direction `v` by `ε v`, `I(t + h)` changes by `-ε h ∫_{Λ × Λ} s(a) v(a, a_*) i(a_*) da da_*`, for
bounded measurable data on a finite feature measure.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, section "Feedback controlled
compartmental models" (the derivation of Eq. (12)). -/
theorem eulerTotalInfected_add_mul [IsFiniteMeasure μ] (h ε : ℝ) {β u v : Λ → Λ → ℝ}
    {γ s i : Λ → ℝ} (hs : Measurable s) (hi : Measurable i) (hγ : Measurable γ)
    (hβ : Measurable (uncurry β)) (hu : Measurable (uncurry u)) (hv : Measurable (uncurry v))
    (hsb : ∃ C, ∀ a, |s a| ≤ C) (hib : ∃ C, ∀ a, |i a| ≤ C) (hγb : ∃ C, ∀ a, |γ a| ≤ C)
    (hβb : ∃ C, ∀ a b, |β a b| ≤ C) (hub : ∃ C, ∀ a b, |u a b| ≤ C)
    (hvb : ∃ C, ∀ a b, |v a b| ≤ C) :
    eulerTotalInfected μ h β (fun a b => u a b + ε * v a b) γ s i =
      eulerTotalInfected μ h β u γ s i - ε * (h * ∫ p, s p.1 * v p.1 p.2 * i p.2 ∂μ.prod μ) := by
  have hsb' : BddAbs s := hsb
  have hib' : BddAbs i := hib
  have hγb' : BddAbs γ := hγb
  have hX1 : ∀ a, Integrable (fun b => (β a b - u a b) * i b) μ := fun a =>
    BddAbs.integrable (((measurable_section hβ a).sub (measurable_section hu a)).mul hi)
      ((((bddAbs_uncurry hβb).sub (bddAbs_uncurry hub)).comp (Prod.mk a)).mul hib)
  have hX2 : ∀ a, Integrable (fun b => v a b * i b) μ := fun a =>
    BddAbs.integrable ((measurable_section hv a).mul hi)
      (((bddAbs_uncurry hvb).comp (Prod.mk a)).mul hib)
  have hYm : Measurable fun a => ∫ b, v a b * i b ∂μ :=
    measurable_integral_right' (F := fun a b => v a b * i b) (hv.mul (hi.comp measurable_snd))
  have hYb : BddAbs fun a => ∫ b, v a b * i b ∂μ :=
    BddAbs.integral (F := fun a b => v a b * i b)
      ((bddAbs_uncurry hvb).mul (hib'.comp Prod.snd))
  have hXm : Measurable fun a => ∫ b, (β a b - u a b) * i b ∂μ :=
    measurable_integral_right' (F := fun a b => (β a b - u a b) * i b)
      ((hβ.sub hu).mul (hi.comp measurable_snd))
  have hXb : BddAbs fun a => ∫ b, (β a b - u a b) * i b ∂μ :=
    BddAbs.integral (F := fun a b => (β a b - u a b) * i b)
      (((bddAbs_uncurry hβb).sub (bddAbs_uncurry hub)).mul (hib'.comp Prod.snd))
  have hE : Integrable (eulerInfected μ h β u γ s i) μ :=
    BddAbs.integrable (((hi.add (((measurable_const (a := h)).mul hs).mul hXm)).sub
      (((measurable_const (a := h)).mul hγ).mul hi)))
      ((hib'.add (((bddAbs_const h).mul hsb).mul hXb)).sub
        (((bddAbs_const h).mul hγb).mul hib))
  have hsY : Integrable (fun a => s a * ∫ b, v a b * i b ∂μ) μ :=
    BddAbs.integrable (hs.mul hYm) (hsb'.mul hYb)
  have hprod : Integrable (fun p : Λ × Λ => s p.1 * v p.1 p.2 * i p.2) (μ.prod μ) :=
    BddAbs.integrable ((hs.comp measurable_fst).mul hv |>.mul (hi.comp measurable_snd))
      (((hsb'.comp Prod.fst).mul (bddAbs_uncurry hvb)).mul
        (hib'.comp Prod.snd))
  have hpt : ∀ a, eulerInfected μ h β (fun a b => u a b + ε * v a b) γ s i a =
      eulerInfected μ h β u γ s i a - ε * (h * (s a * ∫ b, v a b * i b ∂μ)) := by
    intro a
    unfold eulerInfected
    rw [integral_sub_add_mul a ε (hX1 a) (hX2 a)]
    ring
  unfold eulerTotalInfected
  simp_rw [hpt]
  rw [integral_sub hE ((hsY.const_mul h).const_mul ε), integral_const_mul, integral_const_mul,
    integral_prod _ hprod]
  have e : ∀ a, ∫ b, s (a, b).1 * v (a, b).1 (a, b).2 * i (a, b).2 ∂μ =
      s a * ∫ b, v a b * i b ∂μ := by
    intro a
    simp only
    rw [← integral_const_mul]
    congr 1; funext b; ring
  simp_rw [e]

/-- **First variation of the short-horizon cost.** For bounded measurable data on a finite
feature measure, a bounded measurable control `u` and direction `v`, and `ψ` differentiable at
`I(t + h)`, the cost along `u + ε v` has derivative at `ε = 0`
`∫_{Λ × Λ} (ν(a, a_*) u(a, a_*) - h s(a) i(a_*) ψ'(I(t + h))) v(a, a_*) da da_*`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, section "Feedback controlled
compartmental models" (the computation of `D_u J_h(u)` before Eq. (12)). -/
theorem hasDerivAt_shortHorizonCost [IsFiniteMeasure μ] {ψ : ℝ → ℝ} {ν β u v : Λ → Λ → ℝ}
    {h : ℝ} {γ s i : Λ → ℝ} (hs : Measurable s) (hi : Measurable i) (hγ : Measurable γ)
    (hβ : Measurable (uncurry β)) (hν : Measurable (uncurry ν)) (hu : Measurable (uncurry u))
    (hv : Measurable (uncurry v)) (hsb : ∃ C, ∀ a, |s a| ≤ C) (hib : ∃ C, ∀ a, |i a| ≤ C)
    (hγb : ∃ C, ∀ a, |γ a| ≤ C) (hβb : ∃ C, ∀ a b, |β a b| ≤ C)
    (hνb : ∃ C, ∀ a b, |ν a b| ≤ C) (hub : ∃ C, ∀ a b, |u a b| ≤ C)
    (hvb : ∃ C, ∀ a b, |v a b| ≤ C)
    (hψ : DifferentiableAt ℝ ψ (eulerTotalInfected μ h β u γ s i)) :
    HasDerivAt (fun ε => shortHorizonCost μ ψ ν h β γ s i (fun a b => u a b + ε * v a b))
      (∫ p, (ν p.1 p.2 * u p.1 p.2 -
        h * s p.1 * i p.2 * deriv ψ (eulerTotalInfected μ h β u γ s i)) * v p.1 p.2 ∂μ.prod μ)
      0 := by
  set A := eulerTotalInfected μ h β u γ s i with hA
  set B := ∫ p, s p.1 * v p.1 p.2 * i p.2 ∂μ.prod μ with hB
  set P := ∫ p, ν p.1 p.2 * u p.1 p.2 ^ 2 ∂μ.prod μ
  set Q := ∫ p, ν p.1 p.2 * u p.1 p.2 * v p.1 p.2 ∂μ.prod μ with hQ
  set R := ∫ p, ν p.1 p.2 * v p.1 p.2 ^ 2 ∂μ.prod μ
  have hνb' := bddAbs_uncurry hνb
  have hub' := bddAbs_uncurry hub
  have hvb' := bddAbs_uncurry hvb
  have hsb' : BddAbs s := hsb
  have hib' : BddAbs i := hib
  have iP : Integrable (fun p : Λ × Λ => ν p.1 p.2 * u p.1 p.2 ^ 2) (μ.prod μ) :=
    (BddAbs.integrable (ν := μ.prod μ) ((hν.mul hu).mul hu) ((hνb'.mul hub').mul hub')).congr
      (ae_of_all _ fun p => by
        change ν p.1 p.2 * u p.1 p.2 * u p.1 p.2 = ν p.1 p.2 * u p.1 p.2 ^ 2
        ring)
  have iQ : Integrable (fun p : Λ × Λ => ν p.1 p.2 * u p.1 p.2 * v p.1 p.2) (μ.prod μ) :=
    BddAbs.integrable ((hν.mul hu).mul hv) ((hνb'.mul hub').mul hvb')
  have iR : Integrable (fun p : Λ × Λ => ν p.1 p.2 * v p.1 p.2 ^ 2) (μ.prod μ) :=
    (BddAbs.integrable (ν := μ.prod μ) ((hν.mul hv).mul hv) ((hνb'.mul hvb').mul hvb')).congr
      (ae_of_all _ fun p => by
        change ν p.1 p.2 * v p.1 p.2 * v p.1 p.2 = ν p.1 p.2 * v p.1 p.2 ^ 2
        ring)
  have iB : Integrable (fun p : Λ × Λ => s p.1 * v p.1 p.2 * i p.2) (μ.prod μ) :=
    BddAbs.integrable ((hs.comp measurable_fst).mul hv |>.mul (hi.comp measurable_snd))
      (((hsb'.comp Prod.fst).mul hvb').mul (hib'.comp Prod.snd))
  have hJ : ∀ ε, shortHorizonCost μ ψ ν h β γ s i (fun a b => u a b + ε * v a b) =
      ψ (A - ε * (h * B)) + 1 / 2 * (P + 2 * ε * Q + ε ^ 2 * R) := by
    intro ε
    unfold shortHorizonCost
    rw [eulerTotalInfected_add_mul h ε hs hi hγ hβ hu hv hsb hib hγb hβb hub hvb]
    congr 2
    have e : (fun p : Λ × Λ => ν p.1 p.2 * (u p.1 p.2 + ε * v p.1 p.2) ^ 2) = fun p =>
        ν p.1 p.2 * u p.1 p.2 ^ 2 + (2 * ε) * (ν p.1 p.2 * u p.1 p.2 * v p.1 p.2) +
          ε ^ 2 * (ν p.1 p.2 * v p.1 p.2 ^ 2) := by
      funext p; ring
    rw [e, integral_add (iP.fun_add (iQ.const_mul _)) (iR.const_mul _), integral_add iP
      (iQ.const_mul _), integral_const_mul, integral_const_mul]
  have hin : HasDerivAt (fun ε : ℝ => A - ε * (h * B)) (-(h * B)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h * B)).const_sub A
  have hψ' : HasDerivAt ψ (deriv ψ A) (A - 0 * (h * B)) := by
    simpa using hψ.hasDerivAt
  have hq : HasDerivAt (fun ε : ℝ => 1 / 2 * (P + 2 * ε * Q + ε ^ 2 * R)) Q 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => P + 2 * ε * Q + ε ^ 2 * R) (2 * Q) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const Q).const_add P |>.fun_add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const R)
      simpa using this
    simpa using h1.const_mul (1 / 2 : ℝ)
  have hd : HasDerivAt (fun ε => ψ (A - ε * (h * B)) + 1 / 2 * (P + 2 * ε * Q + ε ^ 2 * R))
      (deriv ψ A * -(h * B) + Q) 0 := (hψ'.comp (0 : ℝ) hin).fun_add hq
  rw [show (fun ε => shortHorizonCost μ ψ ν h β γ s i (fun a b => u a b + ε * v a b)) =
    fun ε => ψ (A - ε * (h * B)) + 1 / 2 * (P + 2 * ε * Q + ε ^ 2 * R) from funext hJ]
  refine hd.congr_deriv ?_
  have e : (fun p : Λ × Λ => (ν p.1 p.2 * u p.1 p.2 - h * s p.1 * i p.2 * deriv ψ A) *
      v p.1 p.2) = fun p => ν p.1 p.2 * u p.1 p.2 * v p.1 p.2 -
        (h * deriv ψ A) * (s p.1 * v p.1 p.2 * i p.2) := by
    funext p; ring
  rw [e, integral_sub iQ (iB.const_mul _), integral_const_mul]
  ring

/-- **Stationarity condition of the short-horizon problem.** For bounded measurable data on a
finite feature measure, a bounded measurable control `u` and `ψ` differentiable at `I(t + h)`,
the first variation of `J_h` at `u` vanishes in every bounded measurable direction iff
`ν(a, a_*) u(a, a_*) = h s(a) i(a_*) ψ'(I(t + h))` for almost every `(a, a_*)`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (12). -/
theorem isCritical_shortHorizonCost_iff [IsFiniteMeasure μ] {ψ : ℝ → ℝ} {ν β u : Λ → Λ → ℝ}
    {h : ℝ} {γ s i : Λ → ℝ} (hs : Measurable s) (hi : Measurable i) (hγ : Measurable γ)
    (hβ : Measurable (uncurry β)) (hν : Measurable (uncurry ν)) (hu : Measurable (uncurry u))
    (hsb : ∃ C, ∀ a, |s a| ≤ C) (hib : ∃ C, ∀ a, |i a| ≤ C) (hγb : ∃ C, ∀ a, |γ a| ≤ C)
    (hβb : ∃ C, ∀ a b, |β a b| ≤ C) (hνb : ∃ C, ∀ a b, |ν a b| ≤ C)
    (hub : ∃ C, ∀ a b, |u a b| ≤ C)
    (hψ : DifferentiableAt ℝ ψ (eulerTotalInfected μ h β u γ s i)) :
    (∀ v : Λ → Λ → ℝ, Measurable (uncurry v) → (∃ C, ∀ a b, |v a b| ≤ C) →
      HasDerivAt (fun ε => shortHorizonCost μ ψ ν h β γ s i (fun a b => u a b + ε * v a b))
        0 0) ↔
      ∀ᵐ p ∂μ.prod μ, ν p.1 p.2 * u p.1 p.2 =
        h * s p.1 * i p.2 * deriv ψ (eulerTotalInfected μ h β u γ s i) := by
  set A := eulerTotalInfected μ h β u γ s i
  have hsb' : BddAbs s := hsb
  have hib' : BddAbs i := hib
  constructor
  · intro H
    set w : Λ → Λ → ℝ := fun a b => ν a b * u a b - h * s a * i b * deriv ψ A with hw
    have hwm : Measurable (uncurry w) :=
      (hν.mul hu).sub ((measurable_const.mul (hs.comp measurable_fst)).mul
        (hi.comp measurable_snd) |>.mul measurable_const)
    have hwb : ∃ C, ∀ a b, |w a b| ≤ C := by
      obtain ⟨C, hC⟩ := ((bddAbs_uncurry hνb).mul (bddAbs_uncurry hub)).sub
        ((((bddAbs_const h).mul (hsb'.comp Prod.fst)).mul
          (hib'.comp Prod.snd)).mul (bddAbs_const (deriv ψ A)))
      exact ⟨C, fun a b => hC (a, b)⟩
    have h1 := hasDerivAt_shortHorizonCost hs hi hγ hβ hν hu hwm hsb hib hγb hβb hνb hub hwb hψ
    have h0 := (H w hwm hwb).unique h1
    have hint : Integrable (fun p : Λ × Λ => w p.1 p.2 * w p.1 p.2) (μ.prod μ) := by
      obtain ⟨C, hC⟩ := hwb
      exact integrable_of_abs_le (hwm.mul hwm) fun (p : Λ × Λ) =>
        abs_mul_le' (hC p.1 p.2) (hC p.1 p.2)
    have hz := (integral_eq_zero_iff_of_nonneg
      (fun (p : Λ × Λ) => mul_self_nonneg (w p.1 p.2)) hint).1 h0.symm
    filter_upwards [hz] with p hp
    have := mul_self_eq_zero.1 hp
    simp only [hw] at this
    linarith
  · intro H v hv hvb
    have h1 := hasDerivAt_shortHorizonCost hs hi hγ hβ hν hu hv hsb hib hγb hβb hνb hub hvb hψ
    convert h1 using 1
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [H] with p hp
    have hz : ν p.1 p.2 * u p.1 p.2 -
        h * s p.1 * i p.2 * deriv ψ (eulerTotalInfected μ h β u γ s i) = 0 := sub_eq_zero.mpr hp
    simp [hz]

/-! ### Item 2: the instantaneous feedback limit -/

omit [MeasurableSpace Λ] in
private theorem stepControl_eq_add (κ : Λ → Λ → ℝ) (s i : Λ → ℝ) (c : ℝ) :
    stepControl κ s i c = fun a b => (fun _ _ => (0 : ℝ)) a b + c * (s a * i b / κ a b) := by
  funext a b; unfold stepControl; ring

omit [MeasurableSpace Λ] in
private theorem bdd_div {κ : Λ → Λ → ℝ} {s i : Λ → ℝ} {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hκ : ∀ a b, κ₀ ≤ κ a b) (hsb : ∃ C, ∀ a, |s a| ≤ C) (hib : ∃ C, ∀ a, |i a| ≤ C) :
    ∃ C, ∀ a b, |s a * i b / κ a b| ≤ C := by
  obtain ⟨Cs, hCs⟩ := hsb
  obtain ⟨Ci, hCi⟩ := hib
  refine ⟨Cs * Ci / κ₀, fun a b => ?_⟩
  have hk : 0 < κ a b := hκ₀.trans_le (hκ a b)
  have hC : 0 ≤ Cs * Ci := mul_nonneg ((abs_nonneg _).trans (hCs a)) ((abs_nonneg _).trans (hCi b))
  rw [abs_div, abs_of_pos hk]
  calc |s a * i b| / κ a b ≤ Cs * Ci / κ a b :=
        div_le_div_of_nonneg_right (abs_mul_le' (hCs a) (hCi b)) hk.le
    _ ≤ Cs * Ci / κ₀ := div_le_div_of_nonneg_left hC hκ₀ (hκ a b)

/-- **The infected total is affine in the perception slope.** With the feedback control of one
step at slope `c`, `I(t + h)` equals its value without control minus
`c h ∫_{Λ × Λ} s(a)² i(a_*)² / κ(a, a_*) da da_*`, for bounded measurable data on a finite feature
measure and a measurable penalty `κ ≥ κ₀ > 0`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (12) and the display after Eq.
(11). -/
theorem eulerTotalInfected_stepControl [IsFiniteMeasure μ] (h c : ℝ) {β κ : Λ → Λ → ℝ}
    {γ s i : Λ → ℝ} {κ₀ : ℝ} (hs : Measurable s) (hi : Measurable i) (hγ : Measurable γ)
    (hβ : Measurable (uncurry β)) (hκm : Measurable (uncurry κ))
    (hsb : ∃ C, ∀ a, |s a| ≤ C) (hib : ∃ C, ∀ a, |i a| ≤ C) (hγb : ∃ C, ∀ a, |γ a| ≤ C)
    (hβb : ∃ C, ∀ a b, |β a b| ≤ C) (hκ₀ : 0 < κ₀) (hκ : ∀ a b, κ₀ ≤ κ a b) :
    eulerTotalInfected μ h β (stepControl κ s i c) γ s i =
      eulerTotalInfected μ h β (fun _ _ => 0) γ s i -
        c * (h * ∫ p, s p.1 * (s p.1 * i p.2 / κ p.1 p.2) * i p.2 ∂μ.prod μ) := by
  rw [stepControl_eq_add]
  exact eulerTotalInfected_add_mul h c hs hi hγ hβ measurable_const
    (((hs.comp measurable_fst).mul (hi.comp measurable_snd)).div hκm) hsb hib hγb hβb
    ⟨0, fun _ _ => by simp⟩ (bdd_div hκ₀ hκ hsb hib)

private theorem integral_slope_nonneg {κ : Λ → Λ → ℝ} {s i : Λ → ℝ} {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hκ : ∀ a b, κ₀ ≤ κ a b) :
    0 ≤ ∫ p, s p.1 * (s p.1 * i p.2 / κ p.1 p.2) * i p.2 ∂μ.prod μ := by
  refine integral_nonneg fun p => ?_
  have hk : 0 < κ p.1 p.2 := hκ₀.trans_le (hκ p.1 p.2)
  have e : s p.1 * (s p.1 * i p.2 / κ p.1 p.2) * i p.2 = (s p.1 * i p.2) ^ 2 / κ p.1 p.2 := by
    field_simp
  rw [e]; positivity

/-- **The stationary feedback control of one step exists and is unique.** For a step `h ≥ 0`,
bounded measurable data on a finite feature measure, a measurable penalty `κ ≥ κ₀ > 0` and a
perception function whose derivative `ψ'` is continuous and nondecreasing, exactly one slope
`c` satisfies `c = ψ'(I(t + h))` for the control `s(a) i(a_*) c / κ(a, a_*)`, the slope of
Eq. (12) with penalty `ν = h κ`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (12) and the rescaling `ν = h κ`
after it. -/
theorem existsUnique_stepControl [IsFiniteMeasure μ] {ψ : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    {β κ : Λ → Λ → ℝ} {γ s i : Λ → ℝ} {κ₀ : ℝ} (hs : Measurable s) (hi : Measurable i)
    (hγ : Measurable γ) (hβ : Measurable (uncurry β)) (hκm : Measurable (uncurry κ))
    (hsb : ∃ C, ∀ a, |s a| ≤ C) (hib : ∃ C, ∀ a, |i a| ≤ C) (hγb : ∃ C, ∀ a, |γ a| ≤ C)
    (hβb : ∃ C, ∀ a b, |β a b| ≤ C) (hκ₀ : 0 < κ₀) (hκ : ∀ a b, κ₀ ≤ κ a b)
    (hψc : Continuous (deriv ψ)) (hψm : Monotone (deriv ψ)) :
    ∃! c : ℝ, c = deriv ψ (eulerTotalInfected μ h β (stepControl κ s i c) γ s i) := by
  set A₀ := eulerTotalInfected μ h β (fun _ _ => 0) γ s i
  set K := ∫ p, s p.1 * (s p.1 * i p.2 / κ p.1 p.2) * i p.2 ∂μ.prod μ
  have hK : 0 ≤ K := integral_slope_nonneg hκ₀ hκ
  have hE : ∀ c, eulerTotalInfected μ h β (stepControl κ s i c) γ s i = A₀ - c * (h * K) :=
    fun c => eulerTotalInfected_stepControl h c hs hi hγ hβ hκm hsb hib hγb hβb hκ₀ hκ
  simp_rw [hE]
  set F : ℝ → ℝ := fun c => deriv ψ (A₀ - c * (h * K)) with hF
  have hhK : 0 ≤ h * K := mul_nonneg hh hK
  have hFa : Antitone F := fun x y hxy => hψm (by nlinarith)
  have hg : Continuous fun c => c - F c :=
    continuous_id.sub (hψc.comp (continuous_const.sub (continuous_id.mul continuous_const)))
  have htop : Tendsto (fun c => c - F c) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-F 0) tendsto_id)
    filter_upwards [eventually_ge_atTop 0] with c hc
    have := hFa hc
    simp only [id]
    linarith
  have hbot : Tendsto (fun c => c - F c) atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_right _ (-F 0) tendsto_id)
    filter_upwards [eventually_le_atBot 0] with c hc
    have := hFa hc
    simp only [id]
    linarith
  obtain ⟨c, hc⟩ := hg.surjective htop hbot 0
  refine ⟨c, by simp only [hF] at hc ⊢; linarith, fun c' hc' => ?_⟩
  have hc1 : c = F c := by simp only [hF] at hc ⊢; linarith
  have hc2 : c' = F c' := hc'
  rcases lt_trichotomy c' c with h1 | h1 | h1
  · have := hFa h1.le; linarith
  · exact h1
  · have := hFa h1.le; linarith

/-- **The perception slope of the stationary control converges.** Let `c(h)` be, for every
`h > 0`, a slope with `c(h) = ψ'(I(t + h))` for the control `s(a) i(a_*) c(h) / κ(a, a_*)`.
For bounded measurable data on a finite feature measure, a measurable penalty `κ ≥ κ₀ > 0`,
`ψ'` nondecreasing and continuous at `I(t)`, `c(h) → ψ'(I(t))` as `h → 0⁺`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, the limit `h → 0` after Eq. (12). -/
theorem tendsto_stepControl_slope [IsFiniteMeasure μ] {ψ : ℝ → ℝ} {β κ : Λ → Λ → ℝ}
    {γ s i : Λ → ℝ} {κ₀ : ℝ} (hs : Measurable s) (hi : Measurable i) (hγ : Measurable γ)
    (hβ : Measurable (uncurry β)) (hκm : Measurable (uncurry κ))
    (hsb : ∃ C, ∀ a, |s a| ≤ C) (hib : ∃ C, ∀ a, |i a| ≤ C) (hγb : ∃ C, ∀ a, |γ a| ≤ C)
    (hβb : ∃ C, ∀ a b, |β a b| ≤ C) (hκ₀ : 0 < κ₀) (hκ : ∀ a b, κ₀ ≤ κ a b)
    (hψm : Monotone (deriv ψ)) (hψc : ContinuousAt (deriv ψ) (∫ a, i a ∂μ)) {c : ℝ → ℝ}
    (hc : ∀ h, 0 < h → c h = deriv ψ (eulerTotalInfected μ h β (stepControl κ s i (c h)) γ s i)) :
    Tendsto c (𝓝[>] 0) (𝓝 (deriv ψ (∫ a, i a ∂μ))) := by
  set I₀ := ∫ a, i a ∂μ
  set D := ∫ a, (s a * (∫ b, (β a b - 0) * i b ∂μ) - γ a * i a) ∂μ
  set K := ∫ p, s p.1 * (s p.1 * i p.2 / κ p.1 p.2) * i p.2 ∂μ.prod μ
  have hK : 0 ≤ K := integral_slope_nonneg hκ₀ hκ
  have hA₀ : ∀ h, eulerTotalInfected μ h β (fun _ _ => 0) γ s i = I₀ + h * D := fun h =>
    eulerTotalInfected_eq h hs hi hγ hβ measurable_const hsb hib hγb hβb ⟨0, fun _ _ => by simp⟩
  set x : ℝ → ℝ := fun h => eulerTotalInfected μ h β (stepControl κ s i (c h)) γ s i with hxdef
  have hx : ∀ h, x h = I₀ + h * D - c h * (h * K) := fun h => by
    simp only [hxdef]
    rw [eulerTotalInfected_stepControl h (c h) hs hi hγ hβ hκm hsb hib hγb hβb hκ₀ hκ, hA₀]
  have hbound : ∀ h, 0 < h → |c h| ≤ |deriv ψ (I₀ + h * D)| := by
    intro h hh
    have e : c h = deriv ψ (I₀ + h * D - c h * (h * K)) := by rw [← hx]; exact hc h hh
    have hhK : 0 ≤ h * K := mul_nonneg hh.le hK
    rcases le_or_gt 0 (c h) with h0 | h0
    · have : deriv ψ (I₀ + h * D - c h * (h * K)) ≤ deriv ψ (I₀ + h * D) :=
        hψm (by nlinarith)
      rw [abs_of_nonneg h0]; exact (e.le.trans this).trans (le_abs_self _)
    · have : deriv ψ (I₀ + h * D) ≤ deriv ψ (I₀ + h * D - c h * (h * K)) :=
        hψm (by nlinarith)
      rw [abs_of_neg h0]; linarith [neg_abs_le (deriv ψ (I₀ + h * D))]
  set M := |deriv ψ (I₀ - |D|)| + |deriv ψ (I₀ + |D|)|
  have hM : ∀ h, 0 < h → h ≤ 1 → |c h| ≤ M := by
    intro h hh h1
    have hD : |h * D| ≤ |D| := by
      rw [abs_mul, abs_of_pos hh]; exact mul_le_of_le_one_left (abs_nonneg _) h1
    have lo : deriv ψ (I₀ - |D|) ≤ deriv ψ (I₀ + h * D) := hψm (by linarith [neg_abs_le (h * D)])
    have hi' : deriv ψ (I₀ + h * D) ≤ deriv ψ (I₀ + |D|) := hψm (by linarith [le_abs_self (h * D)])
    refine (hbound h hh).trans (abs_le.2 ⟨?_, ?_⟩)
    · linarith [neg_abs_le (deriv ψ (I₀ - |D|)), abs_nonneg (deriv ψ (I₀ + |D|))]
    · linarith [le_abs_self (deriv ψ (I₀ + |D|)), abs_nonneg (deriv ψ (I₀ - |D|))]
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  have h1 : Tendsto (fun h : ℝ => h * (|D| + M * K)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => h * (|D| + M * K)) (𝓝 0) (𝓝 (0 * (|D| + M * K))) :=
      tendsto_id.mul_const _
    simpa using this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun h => x h - I₀) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hev] with h hh
    rw [hx, Real.norm_eq_abs]
    have e : I₀ + h * D - c h * (h * K) - I₀ = h * (D - c h * K) := by ring
    rw [e, abs_mul, abs_of_pos hh.1]
    refine mul_le_mul_of_nonneg_left ?_ hh.1.le
    calc |D - c h * K| ≤ |D| + |c h| * K := by
          have := abs_sub (D) (c h * K); rwa [abs_mul, abs_of_nonneg hK] at this
      _ ≤ |D| + M * K := by gcongr; exact hM h hh.1 hh.2.le
  have hxT : Tendsto x (𝓝[>] 0) (𝓝 I₀) := by simpa using h2.add_const I₀
  refine (hψc.tendsto.comp hxT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (hc h hh).symm

private theorem integral_stepControl [IsFiniteMeasure μ] {β κ : Λ → Λ → ℝ} {s i : Λ → ℝ}
    {κ₀ : ℝ} (hi : Measurable i) (hβ : Measurable (uncurry β))
    (hκm : Measurable (uncurry κ)) (hsb : ∃ C, ∀ a, |s a| ≤ C) (hib : ∃ C, ∀ a, |i a| ≤ C)
    (hβb : ∃ C, ∀ a b, |β a b| ≤ C) (hκ₀ : 0 < κ₀) (hκ : ∀ a b, κ₀ ≤ κ a b) (a : Λ) (c : ℝ) :
    ∫ b, (β a b - stepControl κ s i c a b) * i b ∂μ =
      ∫ b, β a b * i b ∂μ - c * ∫ b, s a * i b / κ a b * i b ∂μ := by
  have hib' : BddAbs i := hib
  have h1 : Integrable (fun b => β a b * i b) μ :=
    BddAbs.integrable ((measurable_section hβ a).mul hi)
      (((bddAbs_uncurry hβb).comp (Prod.mk a)).mul hib')
  have h2 : Integrable (fun b => s a * i b / κ a b * i b) μ :=
    BddAbs.integrable ((((measurable_const (a := s a)).mul hi).div (measurable_section hκm a)).mul
      hi) (((bddAbs_uncurry (bdd_div hκ₀ hκ hsb hib)).comp (Prod.mk a)).mul hib')
  rw [← integral_const_mul, ← integral_sub h1 (h2.const_mul c)]
  congr 1; funext b; unfold stepControl; ring

/-- **The Euler quotient of the susceptibles tends to the feedback model.** For bounded measurable
`s`, `i`, `γ`, `β` on a finite feature measure, a measurable penalty `κ ≥ κ₀ > 0`, and `ψ'`
nondecreasing and continuous at `I(t)`, with stationary slopes `c(h)` (`c(h) = ψ'(I(t + h))` for
every `h > 0`, where `I(t + h)` is computed by the explicit Euler step under the control
`s(a) i(a_*) c(h) / κ(a, a_*)`), the difference quotient `(s(a, t + h) - s(a)) / h` of that step
tends, as `h → 0⁺`, to `-s(a) ∫_Λ (β(a, a_*) - s(a) i(a_*) ψ'(I(t)) / κ(a, a_*)) i(a_*) da_*`, the
right-hand side of the feedback-controlled model.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (13a) and the limit `h → 0` before
it. -/
theorem tendsto_eulerSusceptible_div [IsFiniteMeasure μ] {ψ : ℝ → ℝ} {β κ : Λ → Λ → ℝ}
    {γ s i : Λ → ℝ} {κ₀ : ℝ} (hs : Measurable s) (hi : Measurable i) (hγ : Measurable γ)
    (hβ : Measurable (uncurry β)) (hκm : Measurable (uncurry κ))
    (hsb : ∃ C, ∀ a, |s a| ≤ C) (hib : ∃ C, ∀ a, |i a| ≤ C) (hγb : ∃ C, ∀ a, |γ a| ≤ C)
    (hβb : ∃ C, ∀ a b, |β a b| ≤ C) (hκ₀ : 0 < κ₀) (hκ : ∀ a b, κ₀ ≤ κ a b)
    (hψm : Monotone (deriv ψ)) (hψc : ContinuousAt (deriv ψ) (∫ a, i a ∂μ)) {c : ℝ → ℝ}
    (hc : ∀ h, 0 < h → c h = deriv ψ (eulerTotalInfected μ h β (stepControl κ s i (c h)) γ s i))
    (a : Λ) :
    Tendsto (fun h => (eulerSusceptible μ h β (stepControl κ s i (c h)) s i a - s a) / h)
      (𝓝[>] 0)
      (𝓝 (-(s a * ∫ b, (β a b - s a * i b * deriv ψ (∫ x, i x ∂μ) / κ a b) * i b ∂μ))) := by
  have hlim := tendsto_stepControl_slope hs hi hγ hβ hκm hsb hib hγb hβb hκ₀ hκ hψm hψc hc
  have hI := integral_stepControl (μ := μ) hi hβ hκm hsb hib hβb hκ₀ hκ a
  have ht : Tendsto
      (fun h => -(s a * (∫ b, β a b * i b ∂μ - c h * ∫ b, s a * i b / κ a b * i b ∂μ)))
      (𝓝[>] 0) (𝓝 (-(s a * (∫ b, β a b * i b ∂μ -
        deriv ψ (∫ x, i x ∂μ) * ∫ b, s a * i b / κ a b * i b ∂μ)))) :=
    (((hlim.mul_const _).const_sub _).const_mul _).neg
  rw [show ∫ b, (β a b - s a * i b * deriv ψ (∫ x, i x ∂μ) / κ a b) * i b ∂μ = _ from
    hI (deriv ψ (∫ x, i x ∂μ))]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := ne_of_gt hh
  unfold eulerSusceptible
  rw [hI (c h)]
  field_simp
  ring

/-- **The Euler quotient of the infected tends to the feedback model.** For bounded measurable `s`,
`i`, `γ`, `β` on a finite feature measure, a measurable penalty `κ ≥ κ₀ > 0`, and `ψ'` nondecreasing
and continuous at `I(t)`, with stationary slopes `c(h)` (`c(h) = ψ'(I(t + h))` for every `h > 0`,
where `I(t + h)` is computed by the explicit Euler step under the control
`s(a) i(a_*) c(h) / κ(a, a_*)`), the difference quotient `(i(a, t + h) - i(a)) / h` of that step
tends, as `h → 0⁺`, to
`s(a) ∫_Λ (β(a, a_*) - s(a) i(a_*) ψ'(I(t)) / κ(a, a_*)) i(a_*) da_* - γ(a) i(a)`, the right-hand
side of the feedback-controlled model.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (13b) and the limit `h → 0` before
it. -/
theorem tendsto_eulerInfected_div [IsFiniteMeasure μ] {ψ : ℝ → ℝ} {β κ : Λ → Λ → ℝ}
    {γ s i : Λ → ℝ} {κ₀ : ℝ} (hs : Measurable s) (hi : Measurable i) (hγ : Measurable γ)
    (hβ : Measurable (uncurry β)) (hκm : Measurable (uncurry κ))
    (hsb : ∃ C, ∀ a, |s a| ≤ C) (hib : ∃ C, ∀ a, |i a| ≤ C) (hγb : ∃ C, ∀ a, |γ a| ≤ C)
    (hβb : ∃ C, ∀ a b, |β a b| ≤ C) (hκ₀ : 0 < κ₀) (hκ : ∀ a b, κ₀ ≤ κ a b)
    (hψm : Monotone (deriv ψ)) (hψc : ContinuousAt (deriv ψ) (∫ a, i a ∂μ)) {c : ℝ → ℝ}
    (hc : ∀ h, 0 < h → c h = deriv ψ (eulerTotalInfected μ h β (stepControl κ s i (c h)) γ s i))
    (a : Λ) :
    Tendsto (fun h => (eulerInfected μ h β (stepControl κ s i (c h)) γ s i a - i a) / h)
      (𝓝[>] 0)
      (𝓝 (s a * (∫ b, (β a b - s a * i b * deriv ψ (∫ x, i x ∂μ) / κ a b) * i b ∂μ) -
        γ a * i a)) := by
  have hlim := tendsto_stepControl_slope hs hi hγ hβ hκm hsb hib hγb hβb hκ₀ hκ hψm hψc hc
  have hI := integral_stepControl (μ := μ) hi hβ hκm hsb hib hβb hκ₀ hκ a
  have ht : Tendsto (fun h => s a * (∫ b, β a b * i b ∂μ - c h * ∫ b, s a * i b / κ a b * i b ∂μ) -
      γ a * i a) (𝓝[>] 0) (𝓝 (s a * (∫ b, β a b * i b ∂μ -
        deriv ψ (∫ x, i x ∂μ) * ∫ b, s a * i b / κ a b * i b ∂μ) - γ a * i a)) :=
    (((hlim.mul_const _).const_sub _).const_mul _).sub_const _
  rw [show ∫ b, (β a b - s a * i b * deriv ψ (∫ x, i x ∂μ) / κ a b) * i b ∂μ = _ from
    hI (deriv ψ (∫ x, i x ∂μ))]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := ne_of_gt hh
  unfold eulerInfected
  rw [hI (c h)]
  field_simp
  ring

/-- **Euler quotients of a feedback solution tend to its derivatives.** Let `(s, i, r)` solve
the feedback-controlled model and fix `t ≥ 0`, with bounded measurable state `s(·, t)`,
`i(·, t)`, recovery rate `γ`, kernel `β` and measurable penalty `κ(·, ·, t) ≥ κ₀ > 0` on a finite
feature measure, and `ψ'` nondecreasing and continuous at `I(t)`. For stationary slopes `c(h)` of
the short-horizon problem started from the state at time `t`, the Euler quotients
`(s(a, t + h) - s(a, t)) / h` and `(i(a, t + h) - i(a, t)) / h` tend to `∂ₜ s(a, t)` and
`∂ₜ i(a, t)` as `h → 0⁺`: the instantaneous strategy inserted in the explicit Euler steps
gives the feedback-controlled model in the limit.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eqs. (10)–(13). -/
theorem IsFeedbackSolution.tendsto_euler_div [IsFiniteMeasure μ] {β : Λ → Λ → ℝ} {γ : Λ → ℝ}
    {κ : Λ → Λ → ℝ → ℝ} {ψ : ℝ → ℝ} {s i r : Λ → ℝ → ℝ}
    (hsol : IsFeedbackSolution μ β γ κ ψ s i r) {t κ₀ : ℝ} (ht : 0 ≤ t)
    (hs : Measurable fun a => s a t) (hi : Measurable fun a => i a t) (hγ : Measurable γ)
    (hβ : Measurable (uncurry β)) (hκm : Measurable (uncurry fun a b => κ a b t))
    (hsb : ∃ C, ∀ a, |s a t| ≤ C) (hib : ∃ C, ∀ a, |i a t| ≤ C) (hγb : ∃ C, ∀ a, |γ a| ≤ C)
    (hβb : ∃ C, ∀ a b, |β a b| ≤ C) (hκ₀ : 0 < κ₀) (hκ : ∀ a b, κ₀ ≤ κ a b t)
    (hψm : Monotone (deriv ψ)) (hψc : ContinuousAt (deriv ψ) (totalInfected μ i t))
    {c : ℝ → ℝ}
    (hc : ∀ h, 0 < h → c h = deriv ψ (eulerTotalInfected μ h β
      (stepControl (fun a b => κ a b t) (fun a => s a t) (fun a => i a t) (c h)) γ
      (fun a => s a t) (fun a => i a t))) (a : Λ) :
    Tendsto (fun h => (eulerSusceptible μ h β
      (stepControl (fun a b => κ a b t) (fun a => s a t) (fun a => i a t) (c h))
      (fun a => s a t) (fun a => i a t) a - s a t) / h) (𝓝[>] 0) (𝓝 (deriv (s a) t)) ∧
    Tendsto (fun h => (eulerInfected μ h β
      (stepControl (fun a b => κ a b t) (fun a => s a t) (fun a => i a t) (c h)) γ
      (fun a => s a t) (fun a => i a t) a - i a t) / h) (𝓝[>] 0) (𝓝 (deriv (i a) t)) := by
  have hsol' : IsSolution μ β γ (feedbackControl μ ψ κ s i) s i r := hsol
  rw [(hsol'.hasDerivAt_s a t ht).deriv, (hsol'.hasDerivAt_i a t ht).deriv]
  exact ⟨tendsto_eulerSusceptible_div hs hi hγ hβ hκm hsb hib hγb hβb hκ₀ hκ hψm hψc hc a,
    tendsto_eulerInfected_div hs hi hγ hβ hκm hsb hib hγb hβb hκ₀ hκ hψm hψc hc a⟩

/-! ### Item 3: admissibility of the feedback control -/

private theorem kernel_lower {β δ φ s₀ η x ib d dbar k : ℝ} (hδ : 0 < δ) (hβ : δ ≤ β)
    (hk : 0 < k) (hs₀ : 0 < s₀) (hφ : 0 ≤ φ) (hφle : φ ≤ s₀ + η) (hx : 0 ≤ x) (hxi : x ≤ ib)
    (hd : d ≤ dbar) (hadm : s₀ * ib * dbar ≤ δ * k) :
    -(η * δ / s₀) ≤ β - φ * x * d / k := by
  rcases le_or_gt d 0 with hd0 | hd0
  · have : φ * x * d / k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hφ hx) hd0) hk.le
    have hη : -(η * δ / s₀) ≤ δ := by
      rcases le_or_gt 0 η with hη | hη
      · have : 0 ≤ η * δ / s₀ := by positivity
        linarith
      · have h1 : -(η * δ / s₀) = (-η) * δ / s₀ := by ring
        have h2 : -η ≤ s₀ := by linarith
        rw [h1, div_le_iff₀ hs₀]
        nlinarith
    linarith
  · have hxd : x * d ≤ ib * dbar := mul_le_mul hxi hd hd0.le (hx.trans hxi)
    set q := x * d / k with hq
    have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hx hd0.le) hk.le
    have hqle : q ≤ δ / s₀ := by
      rw [hq, div_le_div_iff₀ hk hs₀]
      nlinarith
    have e : φ * x * d / k = φ * q := by rw [hq]; ring
    rw [e]
    have h1 : φ * q ≤ (s₀ + η) * (δ / s₀) := by
      rcases le_or_gt 0 (s₀ + η) with h | h
      · exact mul_le_mul hφle hqle hq0 h
      · linarith
    have h2 : (s₀ + η) * (δ / s₀) = δ + η * δ / s₀ := by field_simp
    linarith

/-- **The feedback control is admissible.** Let `(s, i, r)` be a nonnegative solution of the
feedback-controlled model with kernel `β ≥ δ > 0`, penalty `κ > 0` and `ψ'` nondecreasing, and
let `ī` and `Ī` bound `i(a_*, ·)` and `I` on `[0, ∞)` (for example their peaks), with `ī`
integrable. If `δ κ(a, a_*, t) ≥ s₀(a) ī(a_*) ψ'(Ī)` for all `a_*` and `t ≥ 0`, where
`s₀ = s(·, 0)`, then at every feature `a` with `s₀(a) > 0` the susceptible density stays below
`s₀(a)`, the effective kernel `β(a, a_*) - s(a, t) i(a_*, t) ψ'(I(t)) / κ(a, a_*, t)` stays
nonnegative and `s(a, ·)` is nonincreasing on `[0, ∞)`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Proposition 1 and Eq. (14). -/
theorem IsFeedbackSolution.admissible {β : Λ → Λ → ℝ} {γ : Λ → ℝ} {κ : Λ → Λ → ℝ → ℝ}
    {ψ : ℝ → ℝ} {s i r : Λ → ℝ → ℝ} (hsol : IsFeedbackSolution μ β γ κ ψ s i r) {δ : ℝ}
    (hδ : 0 < δ) (hβ : ∀ a b, δ ≤ β a b) (hψ : Monotone (deriv ψ))
    (hκ : ∀ a b t, 0 ≤ t → 0 < κ a b t) (hs : ∀ a t, 0 ≤ t → 0 ≤ s a t)
    (hi : ∀ a t, 0 ≤ t → 0 ≤ i a t) {ibar : Λ → ℝ} {Ibar : ℝ}
    (hibar : ∀ b t, 0 ≤ t → i b t ≤ ibar b) (hIbar : ∀ t, 0 ≤ t → totalInfected μ i t ≤ Ibar)
    (hint : Integrable ibar μ) {a : Λ} (ha : 0 < s a 0)
    (hadm : ∀ b t, 0 ≤ t → s a 0 * ibar b * deriv ψ Ibar ≤ δ * κ a b t) :
    (∀ t, 0 ≤ t → s a t ≤ s a 0) ∧
      (∀ b t, 0 ≤ t → 0 ≤ β a b - feedbackControl μ ψ κ s i a b t) ∧
      AntitoneOn (s a) (Ici 0) := by
  have hsol' : IsSolution μ β γ (feedbackControl μ ψ κ s i) s i r := hsol
  set s₀ := s a 0
  set J := ∫ b, ibar b ∂μ
  have hJ : 0 ≤ J := integral_nonneg fun b => (hi b 0 le_rfl).trans (hibar b 0 le_rfl)
  have hlow : ∀ t, 0 ≤ t → ∀ η, s a t ≤ s₀ + η → ∀ b,
      -(η * δ / s₀) ≤ β a b - feedbackControl μ ψ κ s i a b t := fun t ht η hη b =>
    kernel_lower hδ (hβ a b) (hκ a b t ht) ha (hs a t ht) hη (hi b t ht) (hibar b t ht)
      (hψ (hIbar t ht)) (hadm b t ht)
  have hint_low : ∀ t, 0 ≤ t → ∀ η, 0 ≤ η → s a t ≤ s₀ + η →
      -(η * δ / s₀) * J ≤ ∫ b, (β a b - feedbackControl μ ψ κ s i a b t) * i b t ∂μ := by
    intro t ht η hη hle
    have hm : 0 ≤ η * δ / s₀ := by positivity
    have hpt : ∀ b, -(η * δ / s₀) * ibar b ≤
        (β a b - feedbackControl μ ψ κ s i a b t) * i b t := by
      intro b
      have h1 := mul_le_mul_of_nonneg_right (hlow t ht η hle b) (hi b t ht)
      have h2 : -(η * δ / s₀) * ibar b ≤ -(η * δ / s₀) * i b t := by
        have := hibar b t ht
        nlinarith
      linarith
    by_cases hf : Integrable (fun b => (β a b - feedbackControl μ ψ κ s i a b t) * i b t) μ
    · rw [← integral_const_mul]
      exact integral_mono (hint.const_mul _) hf hpt
    · rw [integral_undef hf]
      nlinarith
  have hle : ∀ t, 0 ≤ t → s a t ≤ s₀ := by
    refine MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici
      (L := (s₀ + 1) * (δ * J / s₀)) (fun t ht => hsol'.hasDerivAt_s a t ht) le_rfl ?_
    intro t ht h1 h2
    have hη : 0 ≤ s a t - s₀ := by linarith
    have hX := hint_low t ht (s a t - s₀) hη (by linarith)
    have hst := hs a t ht
    have hm : 0 ≤ (s a t - s₀) * δ / s₀ * J := by positivity
    have e : (s₀ + 1) * (δ * J / s₀) * (s a t - s₀) =
        (s₀ + 1) * ((s a t - s₀) * δ / s₀ * J) := by ring
    rw [e]
    nlinarith
  have hker : ∀ b t, 0 ≤ t → 0 ≤ β a b - feedbackControl μ ψ κ s i a b t := by
    intro b t ht
    have := hlow t ht 0 (by simpa using hle t ht) b
    simpa using this
  refine ⟨hle, hker, ?_⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht => (hsol'.hasDerivAt_s a t ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ici]
    exact fun t ht => (hsol'.hasDerivAt_s a t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(hsol'.hasDerivAt_s a t (le_of_lt ht)).deriv]
    have hX : 0 ≤ ∫ b, (β a b - feedbackControl μ ψ κ s i a b t) * i b t ∂μ :=
      integral_nonneg fun b => mul_nonneg (hker b t (le_of_lt ht)) (hi b t (le_of_lt ht))
    have := mul_nonneg (hs a t (le_of_lt ht)) hX
    linarith

/-! ### Item 4: homogeneous mixing -/

/-- **Feedback field under homogeneous mixing.** The map
`(S, I) ↦ (-(β - S I ψ'(I) / κ) S I, (β - S I ψ'(I) / κ) S I - γ I)`. `isFeedbackSolution_dirac_iff`
shows that a solution of the feedback-controlled model with a single social class (one-point feature
space, Dirac measure, constant `β`, `γ`, `κ`) obeys this field at every `t ≥ 0`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (15). -/
noncomputable def homogeneousField (β γ κ : ℝ) (ψ : ℝ → ℝ) (S I : ℝ) : ℝ × ℝ :=
  (-((β - S * I * deriv ψ I / κ) * S * I), (β - S * I * deriv ψ I / κ) * S * I - γ * I)

/-- **Solution of the homogeneous-mixing feedback model.** `(S, I)` solves
`S' = -(β - S I ψ'(I) / κ) S I` and `I' = (β - S I ψ'(I) / κ) S I - γ I` at every time `t ≥ 0`
(derivatives in the sense of `HasDerivAt`).

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (15). -/
structure IsHomogeneousSolution (β γ κ : ℝ) (ψ : ℝ → ℝ) (S I : ℝ → ℝ) : Prop where
  /-- Susceptibles are infected at the controlled rate. -/
  hasDerivAt_S : ∀ t, 0 ≤ t → HasDerivAt S (homogeneousField β γ κ ψ (S t) (I t)).1 t
  /-- Infected gain the new infections and recover at rate `γ`. -/
  hasDerivAt_I : ∀ t, 0 ≤ t → HasDerivAt I (homogeneousField β γ κ ψ (S t) (I t)).2 t

/-- **Equilibria have no infected.** For `γ ≠ 0`, the homogeneous-mixing feedback field
vanishes at `(S, I)` iff `I = 0`, whatever `β`, `κ` and `ψ`: no state with a positive
prevalence is an equilibrium.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, the equilibrium analysis after Eq.
(15). -/
theorem homogeneousField_eq_zero_iff {β γ κ : ℝ} {ψ : ℝ → ℝ} (hγ : γ ≠ 0) (S I : ℝ) :
    homogeneousField β γ κ ψ S I = 0 ↔ I = 0 := by
  unfold homogeneousField
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
    rw [h1, zero_sub, neg_eq_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left hγ
  · rintro rfl
    simp

/-- **No nonzero prevalence is held constant.** For `γ ≠ 0`, no solution of the homogeneous-mixing
feedback model keeps the infected fraction at a constant value `I₀ ≠ 0` on an interval
`[t₀, t₁]` with `0 ≤ t₀ < t₁`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, the remark after Eq. (15) that the
flattened state, where `κ β` balances `S I ψ'(I)`, is not an equilibrium. -/
theorem IsHomogeneousSolution.not_forall_eq {β γ κ : ℝ} {ψ : ℝ → ℝ} {S I : ℝ → ℝ}
    (hsol : IsHomogeneousSolution β γ κ ψ S I) (hγ : γ ≠ 0) {t₀ t₁ I₀ : ℝ} (h0 : 0 ≤ t₀)
    (h01 : t₀ < t₁) (hI₀ : I₀ ≠ 0) : ¬ ∀ t ∈ Icc t₀ t₁, I t = I₀ := by
  intro hc
  set c := I₀ * deriv ψ I₀ / κ
  -- On the open interval, `I' = 0`, so `S` solves `S' = -γ I₀` and `β S - c S² = γ`.
  have hrel : ∀ t ∈ Ioo t₀ t₁, β * S t - c * S t ^ 2 = γ ∧
      HasDerivAt S (-(γ * I₀)) t := by
    intro t ht
    have htn : 0 ≤ t := h0.trans ht.1.le
    have hloc : I =ᶠ[𝓝 t] fun _ => I₀ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      exact hc x (Ioo_subset_Icc_self hx)
    have hd0 : HasDerivAt I 0 t := (hasDerivAt_const t I₀).congr_of_eventuallyEq hloc
    have hdI := hsol.hasDerivAt_I t htn
    have hIt : I t = I₀ := hc t (Ioo_subset_Icc_self ht)
    have hu := hdI.unique hd0
    simp only [homogeneousField, hIt] at hu
    have hq : I₀ * (β * S t - c * S t ^ 2 - γ) = 0 := by
      have : I₀ * (β * S t - c * S t ^ 2 - γ) =
          (β - S t * I₀ * deriv ψ I₀ / κ) * S t * I₀ - γ * I₀ := by ring
      rw [this, hu]
    have hq' : β * S t - c * S t ^ 2 = γ := by
      have := (mul_eq_zero.1 hq).resolve_left hI₀
      linarith
    refine ⟨hq', ?_⟩
    have hdS := hsol.hasDerivAt_S t htn
    simp only [homogeneousField, hIt] at hdS
    convert hdS using 1
    have : (β - S t * I₀ * deriv ψ I₀ / κ) * S t * I₀ = I₀ * (β * S t - c * S t ^ 2) := by ring
    rw [this, hq']
    ring
  set d := (t₁ - t₀) / 4 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hp : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → t₀ + k * d ∈ Ioo t₀ t₁ := by
    intro k h1 h3
    have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have h3' : (k : ℝ) ≤ 3 := by exact_mod_cast h3
    constructor <;> nlinarith
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      S (t₀ + (k + 1) * d) - S (t₀ + k * d) = -(γ * I₀) * d := by
    intro k h1 h2
    have hlt : t₀ + k * d < t₀ + (k + 1) * d := by nlinarith
    have hsub : Icc (t₀ + k * d) (t₀ + (k + 1) * d) ⊆ Ioo t₀ t₁ := by
      intro x hx
      have ha := hp k h1 (by omega)
      have hb := hp (k + 1) (by omega) (by omega)
      push_cast at hb
      exact ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope S (fun _ => -(γ * I₀)) hlt
      (fun x hx => (hrel x (hsub hx)).2.continuousAt.continuousWithinAt)
      (fun x hx => (hrel x (hsub (Ioo_subset_Icc_self hx))).2)
    have hne : t₀ + (k + 1) * d - (t₀ + k * d) = d := by ring
    rw [hne] at hslope
    field_simp at hslope
    linarith
  have e1 := (hrel _ (hp 1 le_rfl (by norm_num))).1
  have e2 := (hrel _ (hp 2 (by norm_num) (by norm_num))).1
  have e3 := (hrel _ (hp 3 (by norm_num) le_rfl)).1
  have s12 := hstep 1 le_rfl (by norm_num)
  have s23 := hstep 2 (by norm_num) le_rfl
  push_cast at e1 e2 e3 s12 s23
  norm_num at e1 e2 e3 s12 s23
  set x := S (t₀ + d)
  set e := -(γ * I₀ * d) with he
  have he0 : e ≠ 0 := by
    rw [he]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hγ hI₀) hd0.ne')
  have hx2 : S (t₀ + 2 * d) = x + e := by linarith
  have hx3 : S (t₀ + 3 * d) = x + 2 * e := by linarith
  rw [hx2] at e2
  rw [hx3] at e3
  have hc0 : c * e ^ 2 = 0 := by linear_combination (e1 - 2 * e2 + e3) / (-2)
  have hc : c = 0 := (mul_eq_zero.1 hc0).resolve_right (pow_ne_zero 2 he0)
  rw [hc] at e1 e2
  have hβe : β * e = 0 := by linear_combination e2 - e1
  have hβ : β = 0 := (mul_eq_zero.1 hβe).resolve_right he0
  rw [hβ] at e1
  exact hγ (by linarith)

/-- **One social class gives homogeneous mixing.** On a one-point feature space with the Dirac
measure and constant parameters `β`, `γ`, `κ`, the feedback-controlled model is the
homogeneous-mixing model for `(S, I)` together with `R' = γ I`.

Source: G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured
compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eqs. (13) and (15). -/
theorem isFeedbackSolution_dirac_iff {β γ κ : ℝ} {ψ : ℝ → ℝ} {S I R : ℝ → ℝ} :
    IsFeedbackSolution (Measure.dirac ()) (fun _ _ => β) (fun _ => γ) (fun _ _ _ => κ) ψ
        (fun _ => S) (fun _ => I) (fun _ => R) ↔
      IsHomogeneousSolution β γ κ ψ S I ∧ ∀ t, 0 ≤ t → HasDerivAt R (γ * I t) t := by
  constructor
  · intro h
    have h' : IsSolution (Measure.dirac ()) (fun _ _ => β) (fun _ => γ)
        (feedbackControl (Measure.dirac ()) ψ (fun _ _ _ => κ) (fun _ => S) (fun _ => I))
        (fun _ => S) (fun _ => I) (fun _ => R) := h
    refine ⟨⟨fun t ht => ?_, fun t ht => ?_⟩, fun t ht => h'.hasDerivAt_r () t ht⟩
    · have := h'.hasDerivAt_s () t ht
      simp only [integral_dirac, feedbackControl, totalInfected] at this
      convert this using 1
      simp only [homogeneousField]
      ring
    · have := h'.hasDerivAt_i () t ht
      simp only [integral_dirac, feedbackControl, totalInfected] at this
      convert this using 1
      simp only [homogeneousField]
      ring
  · rintro ⟨h, hR⟩
    refine ⟨fun a t ht => ?_, fun a t ht => ?_, fun a t ht => hR t ht⟩
    · have := h.hasDerivAt_S t ht
      simp only [integral_dirac, feedbackControl, totalInfected]
      convert this using 1
      simp only [homogeneousField]
      ring
    · have := h.hasDerivAt_I t ht
      simp only [integral_dirac, feedbackControl, totalInfected]
      convert this using 1
      simp only [homogeneousField]
      ring

end Domains.Biology.Epidemiology.SociallyStructuredFeedbackSIR
