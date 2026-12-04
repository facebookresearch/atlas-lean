/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Controlled SIR model with a lockdown window of fixed duration

For population fractions `S` (susceptible) and `I` (infectious), a transmission rate `β`, a
removal rate `γ` and a relative contact rate `u : ℝ → ℝ` (the input), the controlled SIR system
studied by P.-A. Bliman and M. Duprez is

  `S' = -u(t) β S I`,   `I' = u(t) β S I - γ I`,   `t ≥ 0`.

The input models social distancing: `u = 1` means no restriction and `u = 0` complete
lockdown; an admissible input takes values in `[α, 1]`, where `α ∈ [0, 1)` is the maximal
lockdown intensity. The basic reproduction number is `R₀ = β / γ`, and the herd-immunity
threshold is `S_herd = 1 / R₀ = γ / β`.

## Conventions

Inputs are measurable and may jump (the bang-bang inputs `bangBang` switch at both ends of the
lockdown window), so solutions are Carathéodory solutions: `IsSolution β γ u S I` asks `S` and
`I` to be continuous on `[0, ∞)`, the incidence `u β S I` to be integrable on every `[0, t]`,
and the integral equations `S(t) = S(0) - ∫₀ᵗ u β S I` and `I(t) = I(0) + ∫₀ᵗ (u β S I - γ I)`
to hold for all `t ≥ 0`. On an open interval where `u` is constant the equations hold
classically (`IsSolution.hasDerivAt_of_eqOn`). Values at negative times play no role. The
first integral `firstIntegral R S I = S + I - R⁻¹ log S` uses Lean's `Real.log` and is only
meaningful for `S > 0`; every statement about it assumes the positivity it needs.

## Main definitions

* `IsSolution β γ u S I`: the controlled SIR system on `[0, ∞)`.
* `lockdownInputs α T T'`: the inputs `U_{α,T,T'}`, measurable with `α ≤ u ≤ 1` on `[T, T']`
  and `u = 1` elsewhere.
* `bangBang α T T'`: the input `u_{T,T'}`, equal to `α` on `[T, T')` and to `1` elsewhere.
* `herdImmunity β γ`: `S_herd = γ / β`.
* `firstIntegral R S I`: `Φ_R(S, I) = S + I - R⁻¹ log S`.
* `switchingFunction γ α D I T`:
  `ψ(T) = 1 - I(T+D)/I(T) + (α - 1) γ ∫_T^{T+D} I(T+D)/I(t) dt`, evaluated on the infectious
  fraction `I = I_T` of the solution under `u_{T,T+D}`.
* `finalSusceptibles`, `optimalFinalSusceptible`, `IsOptimalOnset`: the limits
  `S_∞(u) = lim_{t→∞} S(t)` over all onsets `T ≥ 0` and inputs `u ∈ U_{α,T,T+D}`, their
  supremum `S*_∞`, and the onsets `T` whose bang-bang input `u_{T,T+D}` attains it.

## Main results

* `hasDerivAt_firstIntegral`: `d/dt Φ_R(S, I) = (β u / R - γ) I` (Lemma 1 of the source).
* `IsSolution.eq_mul_exp_of_eqOn`, `IsSolution.firstIntegral_eq_of_eqOn`: on an interval where
  `u ≡ c`, `S(t) = S(a) e^{-c β ∫_a^t I}`, `I(t) = I(a) e^{∫_a^t (c β S - γ)}`, and `Φ_R` with
  `β c / R = γ` is conserved.
* `IsSolution.firstIntegral_eq_of_mem_lockdownInputs`,
  `IsSolution.firstIntegral_eq_of_mem_lockdownInputs_of_le`: `Φ_{R₀}` is conserved before and
  after the window of every input of `U_{α,T,T'}`.
* `IsSolution.finalSize_of_eq_one`: if `u = 1` after `T'` and `S(T'), I(T') > 0`, then
  `S(t) → S∞`, `I(t) → 0`, and `S∞` is the unique root in `(0, S_herd]` of
  `Φ_{R₀}(S∞, 0) = Φ_{R₀}(S(T'), I(T'))` (Lemma 2 of the source). It reuses the long-time
  behaviour of the uncontrolled system (`MathlibExt.Biology.Epidemiology.SIR`).
* `IsSolution.firstIntegral_bangBang_eq`: for `α > 0` the cost of `u_{T,T+D}` is
  `Φ_{R₀}(S(T+D), I(T+D)) = Φ_{R₀}(S₀, I₀) + (γ/β) (1/α - 1) log (S(T+D)/S(T))`.
* `IsSolution.eq_of_complete_lockdown`,
  `IsSolution.switchingFunction_eq_zero_of_complete_lockdown`,
  `IsSolution.firstIntegral_complete_lockdown_eq`: for `α = 0`, `S` is constant and
  `I(t) = I(T) e^{-γ (t - T)}` on the window, so `ψ(T) = 0` for every onset `T`, and the cost
  is `Φ_{R₀}(S₀, I₀) - (1 - e^{-γ D}) I(T)`.

## References

* P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic final
  size?*, Journal of Theoretical Biology 511 (2021) 110557, doi:10.1016/j.jtbi.2020.110557, open
  access as PMC7833531: Section 2 (the model, Eqs. (1)–(4) and (6)) and Section 4 (Lemmas 1 and
  2, and Section 4.4).
-/

@[expose] public section

open Set Filter Real MeasureTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.FiniteDurationLockdown

/-- **Controlled SIR system with a time-varying contact rate.** For a transmission rate `β`, a
removal rate `γ` and an input `u : ℝ → ℝ` (the relative contact rate), the susceptible and
infectious fractions `(S, I)` solve `S' = -u(t) β S I`, `I' = u(t) β S I - γ I` for `t ≥ 0` in
the Carathéodory sense: `S` and `I` are continuous on `[0, ∞)`, the incidence `u β S I` is
integrable on every interval `[0, t]`, and for every `t ≥ 0`
`S(t) = S(0) - ∫₀ᵗ u(s) β S(s) I(s) ds` and `I(t) = I(0) + ∫₀ᵗ (u(s) β S(s) I(s) - γ I(s)) ds`.
Values at negative times are unconstrained.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 2, System (1) (open
access as PMC7833531). -/
structure IsSolution (β γ : ℝ) (u S I : ℝ → ℝ) : Prop where
  /-- The susceptible fraction is continuous on `[0, ∞)`. -/
  continuousOn_susceptible : ContinuousOn S (Ici 0)
  /-- The infectious fraction is continuous on `[0, ∞)`. -/
  continuousOn_infected : ContinuousOn I (Ici 0)
  /-- The incidence `u β S I` is integrable on every `[0, t]`. -/
  intervalIntegrable_incidence :
    ∀ t, 0 ≤ t → IntervalIntegrable (fun s => u s * β * S s * I s) volume 0 t
  /-- Susceptibles are infected at rate `u β S I`. -/
  susceptible_eq : ∀ t, 0 ≤ t → S t = S 0 - ∫ s in (0 : ℝ)..t, u s * β * S s * I s
  /-- Infectives gain new infections at rate `u β S I` and are removed at rate `γ`. -/
  infected_eq :
    ∀ t, 0 ≤ t → I t = I 0 + ∫ s in (0 : ℝ)..t, (u s * β * S s * I s - γ * I s)

/-- **Lockdown inputs on a window.** For a maximal lockdown intensity `α` and a window
`[T, T']`, `U_{α,T,T'}` is the set of measurable inputs `u : ℝ → ℝ` with `α ≤ u(t) ≤ 1` for
every `t ∈ [T, T']` and `u(t) = 1` for every other `t`. The constraints hold at every point,
whereas the source takes its inputs in `L^∞(0, ∞)` with the constraints holding almost
everywhere. For `T' < T` the window is empty and the conditions read `u(t) = 1` for every `t`.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 2, the set
`U_{α,T,T'}` defined before Eq. (3) (open access as PMC7833531). -/
def lockdownInputs (α T T' : ℝ) : Set (ℝ → ℝ) :=
  {u | Measurable u ∧ (∀ t ∈ Icc T T', α ≤ u t ∧ u t ≤ 1) ∧ ∀ t ∉ Icc T T', u t = 1}

/-- **Bang-bang lockdown input.** For a lockdown intensity `α` and a window `[T, T')`, the input
`u_{T,T'}` equals `α` at the times `T ≤ t < T'` and `1` at all other times; for `0 ≤ T ≤ T'` it
is `1_{[0,T)} + α 1_{[T,T')} + 1_{[T',∞)}` on `[0, ∞)`: maximal lockdown on the window and no
restriction elsewhere. The source writes the indicators with closed intervals; this definition
takes the window half-open, so `u_{T,T'}(T') = 1`.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 2, Eq. (3) (open access
as PMC7833531). -/
noncomputable def bangBang (α T T' : ℝ) (t : ℝ) : ℝ :=
  if t ∈ Ico T T' then α else 1

/-- **Herd-immunity threshold of the SIR model.** For a transmission rate `β` and a removal rate
`γ`, `S_herd = γ / β`, which the source writes as `1 / R₀` with the basic reproduction number
`R₀ = β / γ`. For `β = 0`, Lean's `x / 0 = 0` gives `S_herd = 0`.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 2, Eq. (2) (open access
as PMC7833531). -/
noncomputable def herdImmunity (β γ : ℝ) : ℝ := γ / β

/-- **First integral of the SIR system.** For a parameter `R` and fractions `S` and `I`,
`Φ_R(S, I) = S + I - R⁻¹ log S`; the source uses it for `R > 0` and `S > 0`. Lean's junk
values are `Φ_0(S, I) = S + I` (from `0⁻¹ = 0`), `Φ_R(0, I) = I` (from `log 0 = 0`) and
`Φ_R(S, I) = S + I - R⁻¹ log |S|` for `S < 0` (from `log S = log |S|`).

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 4.1, Eq. (10) (open
access as PMC7833531). -/
noncomputable def firstIntegral (R S I : ℝ) : ℝ := S + I - R⁻¹ * log S

/-- **Switching function of the lockdown onset.** For a removal rate `γ`, a lockdown intensity
`α`, a duration `D`, an onset `T` and the infectious fraction `I = I_T` of the solution under the
bang-bang input `u_{T,T+D}` (`bangBang α T (T + D)`),
`ψ(T) = 1 - I(T+D)/I(T) + (α - 1) γ ∫_T^{T+D} I(T+D)/I(t) dt`.
If `I(T) = 0`, Lean's `x / 0 = 0` makes the quotient `I(T+D)/I(T)` equal to `0`, so
`ψ(T) = 1 + (α - 1) γ ∫_T^{T+D} I(T+D)/I(t) dt`; likewise the integrand is `0` at every `t` with
`I(t) = 0`. The interval integral is `0` when the integrand is not integrable between `T` and
`T + D`, and it is oriented (`∫_T^{T+D} = -∫_{T+D}^T`) when `D < 0`.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 2, Eq. (4) (open access
as PMC7833531). -/
noncomputable def switchingFunction (γ α D : ℝ) (I : ℝ → ℝ) (T : ℝ) : ℝ :=
  1 - I (T + D) / I T + (α - 1) * γ * ∫ t in T..T + D, I (T + D) / I t

/-- **Attainable final susceptible fractions.** For rates `β, γ`, a lockdown intensity `α`, a
duration `D` and initial fractions `(S₀, I₀)`, the set of the limits `S_∞(u) = lim_{t→∞} S(t)`
over all onsets `T ≥ 0`, all inputs `u ∈ U_{α,T,T+D}` (`lockdownInputs α T (T + D)`) and all
solutions `(S, I)` under `u` with `S(0) = S₀` and `I(0) = I₀` whose `S` converges.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 2, the problem
`(P_{α,D})` of Theorem 1 (open access as PMC7833531). -/
def finalSusceptibles (β γ α D S₀ I₀ : ℝ) : Set ℝ :=
  {L | ∃ T, 0 ≤ T ∧ ∃ u ∈ lockdownInputs α T (T + D), ∃ S I : ℝ → ℝ,
    IsSolution β γ u S I ∧ S 0 = S₀ ∧ I 0 = I₀ ∧ Tendsto S atTop (𝓝 L)}

/-- **Optimal final susceptible fraction.** For rates `β, γ`, a lockdown intensity `α`, a
duration `D` and initial fractions `(S₀, I₀)`,
`S*_∞ = sup_{T ≥ 0} sup_{u ∈ U_{α,T,T+D}} S_∞(u)`, the supremum (`sSup`) of
`finalSusceptibles β γ α D S₀ I₀`; Lean's `sSup` on `ℝ` is `0` for the empty set and for a set
with no upper bound.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 2, Eq. (6) (open access
as PMC7833531). -/
noncomputable def optimalFinalSusceptible (β γ α D S₀ I₀ : ℝ) : ℝ :=
  sSup (finalSusceptibles β γ α D S₀ I₀)

/-- **Optimal onset of a lockdown window.** For rates `β, γ`, a lockdown intensity `α`, a
duration `D` and initial fractions `(S₀, I₀)`, an onset `T` is optimal when `T ≥ 0` and some
solution `(S, I)` under the bang-bang input `u_{T,T+D}` (`bangBang α T (T + D)`) with
`S(0) = S₀` and `I(0) = I₀` has `S(t) → S*_∞` (`optimalFinalSusceptible β γ α D S₀ I₀`).

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 2, Theorem 1 and Eq. (6)
(open access as PMC7833531). -/
def IsOptimalOnset (β γ α D S₀ I₀ T : ℝ) : Prop :=
  0 ≤ T ∧ ∃ S I : ℝ → ℝ, IsSolution β γ (bangBang α T (T + D)) S I ∧ S 0 = S₀ ∧ I 0 = I₀ ∧
    Tendsto S atTop (𝓝 (optimalFinalSusceptible β γ α D S₀ I₀))

/-- **The herd-immunity threshold is the reciprocal of the basic reproduction number.**
`S_herd = γ / β = (β / γ)⁻¹ = 1 / R₀` for all real `β, γ`. -/
theorem herdImmunity_eq_inv (β γ : ℝ) : herdImmunity β γ = (β / γ)⁻¹ :=
  (inv_div β γ).symm

/-- **Bang-bang input inside the window.** For `T ≤ t < T'`, `u_{T,T'}(t) = α`. -/
theorem bangBang_of_mem {α T T' t : ℝ} (ht : t ∈ Ico T T') : bangBang α T T' t = α := by
  simp [bangBang, ht]

/-- **Bang-bang input outside the window.** For `t ∉ [T, T')`, `u_{T,T'}(t) = 1`. -/
theorem bangBang_of_notMem {α T T' t : ℝ} (ht : t ∉ Ico T T') : bangBang α T T' t = 1 := by
  simp [bangBang, ht]

/-- **The bang-bang input is a lockdown input.** For a lockdown intensity `α ≤ 1` and any window
`[T, T']`, the input `u_{T,T'}` (`bangBang α T T'`) belongs to `U_{α,T,T'}`
(`lockdownInputs α T T'`). -/
theorem bangBang_mem_lockdownInputs {α : ℝ} (hα : α ≤ 1) (T T' : ℝ) :
    bangBang α T T' ∈ lockdownInputs α T T' := by
  refine ⟨?_, fun t _ => ?_, fun t ht => bangBang_of_notMem fun h => ht (Ico_subset_Icc_self h)⟩
  · unfold bangBang
    exact Measurable.ite measurableSet_Ico measurable_const measurable_const
  · unfold bangBang
    split_ifs
    · exact ⟨le_rfl, hα⟩
    · exact ⟨hα, le_rfl⟩

/-- **Rate of change of the first integral.** If at a time `t` the fractions satisfy
`S' = -v β S I` and `I' = v β S I - γ I` (the controlled SIR system with contact rate
`v = u(t)`) and `S(t) ≠ 0`, then for every `R` the function `Φ_R(S, I) = S + I - R⁻¹ log S`
has derivative `(β v / R - γ) I(t)` at `t`. (For `R = 0`, Lean's `0⁻¹ = 0` and `x / 0 = 0` make
both sides the derivative `-γ I(t)` of `S + I`.)

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 4.1, Lemma 1, Eq. (11)
(open access as PMC7833531). -/
theorem hasDerivAt_firstIntegral {S I : ℝ → ℝ} {β γ v R t : ℝ}
    (hS : HasDerivAt S (-(v * β * S t * I t)) t)
    (hI : HasDerivAt I (v * β * S t * I t - γ * I t) t) (hS0 : S t ≠ 0) :
    HasDerivAt (fun s => firstIntegral R (S s) (I s)) ((β * v / R - γ) * I t) t := by
  have key : -(v * β * S t * I t) / S t = -(v * β * I t) := by
    field_simp
  exact ((hS.add hI).sub ((hS.log hS0).const_mul R⁻¹)).congr_deriv (by rw [key]; ring)

/-- A function continuous on `[a, b]` with zero derivative on `(a, b)` is constant on `[a, b]`. -/
private theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) {t : ℝ} (ht : t ∈ Icc a b) : f t = f a := by
  rcases ht.1.eq_or_lt with rfl | hat
  · rfl
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hat
    (hf.mono (Icc_subset_Icc_right ht.2)) fun x hx => hd x ⟨hx.1, hx.2.trans_le ht.2⟩
  have hc' : (f t - f a) / (t - a) = 0 := hc.symm
  rcases div_eq_zero_iff.1 hc' with h | h
  · linarith
  · exact absurd h (sub_ne_zero.2 hat.ne')

/-- Integrating factor: if `y' = g y` on `(a, b)`, with `y` and `g` continuous on `[a, b]`, then
`y(t) = y(a) e^{∫_a^t g}` on `[a, b]`. -/
private theorem eq_mul_exp_integral {y g : ℝ → ℝ} {a b : ℝ} (hy : ContinuousOn y (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt y (g x * y x) x) {t : ℝ}
    (ht : t ∈ Icc a b) : y t = y a * exp (∫ s in a..t, g s) := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hgi : ∀ x ∈ Icc a b, IntervalIntegrable g volume a x := fun x hx =>
    (hg.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  have hEc : ContinuousOn (fun x => ∫ s in a..x, g s) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' (hgi b ⟨hab, le_rfl⟩)
      left_mem_uIcc
    rwa [uIcc_of_le hab] at this
  have hEd : ∀ x ∈ Ioo a b, HasDerivAt (fun x => ∫ s in a..x, g s) (g x) x := fun x hx =>
    intervalIntegral.integral_hasDerivAt_right (hgi x (Ioo_subset_Icc_self hx))
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hg.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hF := eq_of_hasDerivAt_zero (f := fun x => y x * exp (-∫ s in a..x, g s))
    (hy.mul (continuous_exp.comp_continuousOn hEc.neg))
    (fun x hx => ((hd x hx).mul (hEd x hx).neg.exp).congr_deriv (by ring)) ht
  simp only [intervalIntegral.integral_same, neg_zero, exp_zero, mul_one] at hF
  calc y t = y t * exp (-∫ s in a..t, g s) * exp (∫ s in a..t, g s) := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ = y a * exp (∫ s in a..t, g s) := by rw [hF]

/-- Derivative of a function given by an integral equation, at an interior point of an interval
`(a, b) ⊆ [0, ∞)` on which the integrand agrees with a continuous function. -/
private theorem hasDerivAt_of_integral_eq {F f g : ℝ → ℝ} {a b t : ℝ} (ha : 0 ≤ a)
    (ht : t ∈ Ioo a b) (hF : ∀ x, 0 ≤ x → F x = F 0 + ∫ s in (0 : ℝ)..x, f s)
    (hint : IntervalIntegrable f volume 0 t) (hfg : EqOn f g (Ioo a b))
    (hg : ContinuousOn g (Ioo a b)) : HasDerivAt F (g t) t := by
  have ht0 : 0 < t := ha.trans_lt ht.1
  have hfc : ContinuousOn f (Ioo a b) := hg.congr hfg
  have hd := (intervalIntegral.integral_hasDerivAt_right hint
    (hfc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hfc.continuousAt (Ioo_mem_nhds ht.1 ht.2))).const_add (F 0)
  rw [hfg ht] at hd
  exact hd.congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds ht0) fun x hx => hF x (le_of_lt hx))

namespace IsSolution

variable {β γ : ℝ} {u S I : ℝ → ℝ}

/-- **The controlled SIR equations hold classically where the input is constant.** If `(S, I)`
solves the controlled SIR system (`IsSolution β γ u S I`) and `u ≡ c` on an open interval
`(a, b)` with `a ≥ 0`, then at every `t ∈ (a, b)` the fractions are differentiable with
`S'(t) = -c β S(t) I(t)` and `I'(t) = c β S(t) I(t) - γ I(t)`. -/
theorem hasDerivAt_of_eqOn (h : IsSolution β γ u S I) {a b c t : ℝ} (ha : 0 ≤ a)
    (hu : EqOn u (fun _ => c) (Ioo a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt S (-(c * β * S t * I t)) t ∧ HasDerivAt I (c * β * S t * I t - γ * I t) t := by
  have hsub : Ioo a b ⊆ Ici 0 := fun x hx => ha.trans hx.1.le
  have hSc := h.continuousOn_susceptible.mono hsub
  have hIc := h.continuousOn_infected.mono hsub
  have ht0 : 0 ≤ t := hsub ht
  have hIi : IntervalIntegrable (fun s => γ * I s) volume 0 t :=
    ((h.continuousOn_infected.mono (by rw [uIcc_of_le ht0]; exact Icc_subset_Ici_self)
      ).intervalIntegrable).const_mul γ
  constructor
  · exact hasDerivAt_of_integral_eq (f := fun s => -(u s * β * S s * I s))
      (g := fun s => -(c * β * S s * I s)) ha ht
      (fun x hx => by
        rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]
        exact h.susceptible_eq x hx)
      (h.intervalIntegrable_incidence t ht0).neg (fun x hx => by simp only [hu hx])
      ((continuousOn_const.mul hSc).mul hIc).neg
  · exact hasDerivAt_of_integral_eq (f := fun s => u s * β * S s * I s - γ * I s)
      (g := fun s => c * β * S s * I s - γ * I s) ha ht h.infected_eq
      ((h.intervalIntegrable_incidence t ht0).sub hIi) (fun x hx => by simp only [hu hx])
      (((continuousOn_const.mul hSc).mul hIc).sub (continuousOn_const.mul hIc))

/-- **Integrating-factor form on an interval of constant input.** If `(S, I)` solves the
controlled SIR system and `u ≡ c` on `(a, b)` with `a ≥ 0`, then for every `t ∈ [a, b]`,
`S(t) = S(a) e^{-c β ∫_a^t I}` and `I(t) = I(a) e^{∫_a^t (c β S - γ)}`. -/
theorem eq_mul_exp_of_eqOn (h : IsSolution β γ u S I) {a b c : ℝ} (ha : 0 ≤ a)
    (hu : EqOn u (fun _ => c) (Ioo a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    S t = S a * exp (-(c * β * ∫ s in a..t, I s)) ∧
      I t = I a * exp (∫ s in a..t, (c * β * S s - γ)) := by
  have hsub : Icc a b ⊆ Ici 0 := fun x hx => ha.trans hx.1
  have hSc := h.continuousOn_susceptible.mono hsub
  have hIc := h.continuousOn_infected.mono hsub
  constructor
  · have := eq_mul_exp_integral (g := fun s => -(c * β) * I s) hSc
      (continuousOn_const.mul hIc)
      (fun x hx => (h.hasDerivAt_of_eqOn ha hu hx).1.congr_deriv (by ring)) ht
    rwa [intervalIntegral.integral_const_mul, neg_mul] at this
  · exact eq_mul_exp_integral (g := fun s => c * β * S s - γ) hIc
      ((continuousOn_const.mul hSc).sub continuousOn_const)
      (fun x hx => (h.hasDerivAt_of_eqOn ha hu hx).2.congr_deriv (by ring)) ht

/-- **Positivity on an interval of constant input.** If `(S, I)` solves the controlled SIR
system and `u` is constant on `(a, b)` with `a ≥ 0`, then for every `t ∈ [a, b]`, `S(a) > 0`
implies `S(t) > 0` and `I(a) > 0` implies `I(t) > 0`. -/
theorem pos_of_eqOn (h : IsSolution β γ u S I) {a b c : ℝ} (ha : 0 ≤ a)
    (hu : EqOn u (fun _ => c) (Ioo a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    (0 < S a → 0 < S t) ∧ (0 < I a → 0 < I t) := by
  obtain ⟨hS, hI⟩ := h.eq_mul_exp_of_eqOn ha hu ht
  exact ⟨fun h0 => by rw [hS]; positivity, fun h0 => by rw [hI]; positivity⟩

/-- **Conservation of the first integral on an interval of constant input.** If `(S, I)` solves
the controlled SIR system, `u ≡ c` on `(a, b)` with `a ≥ 0`, `β c / R = γ` (that is,
`R = c R₀` with `R₀ = β / γ`) and `S(a) > 0`, then `Φ_R(S(t), I(t)) = Φ_R(S(a), I(a))` for every
`t ∈ [a, b]`, where `Φ_R(S, I) = S + I - R⁻¹ log S`.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 4.1, Lemma 1 (open
access as PMC7833531). -/
theorem firstIntegral_eq_of_eqOn (h : IsSolution β γ u S I) {a b c R : ℝ} (ha : 0 ≤ a)
    (hu : EqOn u (fun _ => c) (Ioo a b)) (hR : β * c / R = γ) (hS : 0 < S a) {t : ℝ}
    (ht : t ∈ Icc a b) : firstIntegral R (S t) (I t) = firstIntegral R (S a) (I a) := by
  have hsub : Icc a b ⊆ Ici 0 := fun x hx => ha.trans hx.1
  have hpos : ∀ x ∈ Icc a b, 0 < S x := fun x hx => (h.pos_of_eqOn ha hu hx).1 hS
  have hSc := h.continuousOn_susceptible.mono hsub
  refine eq_of_hasDerivAt_zero (f := fun s => firstIntegral R (S s) (I s))
    ((hSc.add (h.continuousOn_infected.mono hsub)).sub
      (continuousOn_const.mul (hSc.log fun x hx => (hpos x hx).ne'))) (fun x hx => ?_) ht
  obtain ⟨hdS, hdI⟩ := h.hasDerivAt_of_eqOn ha hu hx
  exact (hasDerivAt_firstIntegral hdS hdI (hpos x (Ioo_subset_Icc_self hx)).ne').congr_deriv
    (by rw [hR, sub_self, zero_mul])

/-- `β · 1 / (β / γ) = γ` for `β ≠ 0`: the input `u ≡ 1` conserves `Φ_{R₀}`, `R₀ = β / γ`. -/
private theorem mul_one_div_div {β γ : ℝ} (hβ : β ≠ 0) : β * 1 / (β / γ) = γ := by
  rw [mul_one, div_div_eq_mul_div, mul_div_cancel_left₀ _ hβ]

/-- **Conservation after the input returns to `1`.** If `(S, I)` solves the controlled SIR
system, `u(t) = 1` for every `t > T'` with `T' ≥ 0`, `β ≠ 0` and `S(T') > 0`, then
`Φ_{R₀}(S(t), I(t)) = Φ_{R₀}(S(T'), I(T'))` for every `t ≥ T'`, with `R₀ = β / γ`. -/
theorem firstIntegral_eq_of_eq_one_of_le (h : IsSolution β γ u S I) {T' : ℝ} (hT' : 0 ≤ T')
    (hu : ∀ t, T' < t → u t = 1) (hβ : β ≠ 0) (hS : 0 < S T') {t : ℝ} (ht : T' ≤ t) :
    firstIntegral (β / γ) (S t) (I t) = firstIntegral (β / γ) (S T') (I T') :=
  h.firstIntegral_eq_of_eqOn (b := t) hT' (fun x hx => hu x hx.1) (mul_one_div_div hβ) hS
    ⟨ht, le_rfl⟩

/-- **Conservation before the lockdown window.** If `(S, I)` solves the controlled SIR system
with an input `u ∈ U_{α,T,T'}` (`lockdownInputs α T T'`), `β ≠ 0` and `S(0) > 0`, then
`Φ_{R₀}(S(t), I(t)) = Φ_{R₀}(S(0), I(0))` for every `t ∈ [0, T]`, with `R₀ = β / γ`.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 4.1, Lemma 1, and
Section 4.4, Eq. (18) (open access as PMC7833531). -/
theorem firstIntegral_eq_of_mem_lockdownInputs (h : IsSolution β γ u S I) {α T T' : ℝ}
    (hu : u ∈ lockdownInputs α T T') (hβ : β ≠ 0) (hS₀ : 0 < S 0) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    firstIntegral (β / γ) (S t) (I t) = firstIntegral (β / γ) (S 0) (I 0) :=
  h.firstIntegral_eq_of_eqOn le_rfl (fun x hx => hu.2.2 x fun hx' => (not_le.2 hx.2) hx'.1)
    (mul_one_div_div hβ) hS₀ ht

/-- **Conservation after the lockdown window.** If `(S, I)` solves the controlled SIR system
with an input `u ∈ U_{α,T,T'}` (`lockdownInputs α T T'`), `T' ≥ 0`, `β ≠ 0` and `S(T') > 0`,
then `Φ_{R₀}(S(t), I(t)) = Φ_{R₀}(S(T'), I(T'))` for every `t ≥ T'`, with `R₀ = β / γ`.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 4.1, Lemma 1 and the
remark after Lemma 2 (open access as PMC7833531). -/
theorem firstIntegral_eq_of_mem_lockdownInputs_of_le (h : IsSolution β γ u S I) {α T T' : ℝ}
    (hu : u ∈ lockdownInputs α T T') (hβ : β ≠ 0) (hT' : 0 ≤ T') (hS : 0 < S T') {t : ℝ}
    (ht : T' ≤ t) :
    firstIntegral (β / γ) (S t) (I t) = firstIntegral (β / γ) (S T') (I T') :=
  h.firstIntegral_eq_of_eq_one_of_le hT' (fun x hx => hu.2.2 x fun hx' => (not_le.2 hx) hx'.2) hβ
    hS ht

/-- **Final size after the input returns to `1`.** Let `(S, I)` solve the controlled SIR system
with `β > 0` and `γ > 0`, and let `u(t) = 1` for every `t > T'`, with `T' ≥ 0`, `S(T') > 0` and
`I(T') > 0`. Then `S(t) → S∞` and `I(t) → 0` as `t → ∞`, where `S∞ ∈ (0, S_herd]`
(`S_herd = γ / β`) and `S∞` is the unique root in `(0, S_herd]` of
`Φ_{R₀}(x, 0) = Φ_{R₀}(S(T'), I(T'))`, with `R₀ = β / γ` and `Φ_R(S, I) = S + I - R⁻¹ log S`.
(The source states the root in `[0, S_herd]`; `x = 0` lies outside the domain of `log`.)

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 2 (`S_∞(u) ≤ S_herd`
when `u = 1` after a finite time) and Section 4.1, Lemma 2 (open access as PMC7833531). -/
theorem finalSize_of_eq_one (h : IsSolution β γ u S I) (hβ : 0 < β) (hγ : 0 < γ) {T' : ℝ}
    (hT' : 0 ≤ T') (hu : ∀ t, T' < t → u t = 1) (hS : 0 < S T') (hI : 0 < I T') :
    ∃ Sinf, Tendsto S atTop (𝓝 Sinf) ∧ Tendsto I atTop (𝓝 0) ∧
      Sinf ∈ Ioc 0 (herdImmunity β γ) ∧
      firstIntegral (β / γ) Sinf 0 = firstIntegral (β / γ) (S T') (I T') ∧
      ∀ x ∈ Ioc 0 (herdImmunity β γ),
        firstIntegral (β / γ) x 0 = firstIntegral (β / γ) (S T') (I T') → x = Sinf := by
  have hu' : ∀ b, EqOn u (fun _ => 1) (Ioo T' b) := fun b x hx => hu x hx.1
  have hpos : ∀ t, T' ≤ t → 0 < S t ∧ 0 < I t := fun t ht =>
    ⟨(h.pos_of_eqOn hT' (hu' t) ⟨ht, le_rfl⟩).1 hS, (h.pos_of_eqOn hT' (hu' t) ⟨ht, le_rfl⟩).2 hI⟩
  -- The tail after `t₀ = T' + 1`, shifted to start at time `0`, solves the uncontrolled system.
  set t₀ := T' + 1 with ht₀
  have hd : ∀ t, 0 ≤ t → HasDerivAt S (-(1 * β * S (t₀ + t) * I (t₀ + t))) (t₀ + t) ∧
      HasDerivAt I (1 * β * S (t₀ + t) * I (t₀ + t) - γ * I (t₀ + t)) (t₀ + t) := fun t ht =>
    h.hasDerivAt_of_eqOn hT' (hu' (t₀ + t + 1)) ⟨by linarith, by linarith⟩
  have hsol : MathlibExt.Biology.Epidemiology.SIR.IsSolution β γ 1 (fun t => S (t₀ + t))
      (fun t => I (t₀ + t)) (fun t => S t₀ + I t₀ - S (t₀ + t) - I (t₀ + t)) :=
    ⟨fun t ht => ((hd t ht).1.comp_const_add t₀ t).congr_deriv (by ring),
      fun t ht => ((hd t ht).2.comp_const_add t₀ t).congr_deriv (by ring),
      fun t ht => ((((hd t ht).1.comp_const_add t₀ t).const_sub (S t₀ + I t₀)).sub
        ((hd t ht).2.comp_const_add t₀ t)).congr_deriv (by ring)⟩
  have hS0 : 0 < S (t₀ + 0) := by simpa using (hpos t₀ (by linarith)).1
  have hI0 : 0 < I (t₀ + 0) := by simpa using (hpos t₀ (by linarith)).2
  obtain ⟨Sinf, Rinf, hSl, hIl, -, -, -, -, hfs⟩ :=
    hsol.tendsto_final_size hβ.le hγ zero_le_one hS0.le hI0.le (by simp)
  have hshift : Tendsto (fun t => t - t₀) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).congr fun t => by simp [sub_eq_add_neg]
  have hSl' : Tendsto S atTop (𝓝 Sinf) := (hSl.comp hshift).congr fun t => by simp
  have hIl' : Tendsto I atTop (𝓝 0) := (hIl.comp hshift).congr fun t => by simp
  have hSinf : 0 < Sinf := by
    rw [hfs]
    exact mul_pos hS0 (exp_pos _)
  -- `Φ_{R₀}` is conserved after `T'`, so its value at `T'` is its limit `Φ_{R₀}(S∞, 0)`.
  have hcons : ∀ t, T' ≤ t →
      firstIntegral (β / γ) (S t) (I t) = firstIntegral (β / γ) (S T') (I T') := fun t ht =>
    h.firstIntegral_eq_of_eq_one_of_le hT' hu hβ.ne' hS ht
  have hlim : Tendsto (fun t => firstIntegral (β / γ) (S t) (I t)) atTop
      (𝓝 (firstIntegral (β / γ) Sinf 0)) :=
    (hSl'.add hIl').sub ((hSl'.log hSinf.ne').const_mul _)
  have hΦ : firstIntegral (β / γ) Sinf 0 = firstIntegral (β / γ) (S T') (I T') :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
      (eventually_atTop.2 ⟨T', fun t ht => (hcons t ht).symm⟩))
  -- `S∞ ≤ S_herd`: otherwise `I` would increase along the tail, while `I(t) → 0`.
  have hle : Sinf ≤ herdImmunity β γ := by
    by_contra hlt
    have hlt : γ / β < Sinf := not_le.1 hlt
    have hanti := hsol.antitoneOn_susceptible hβ.le hγ.le zero_le_one hS0.le hI0.le (by simp)
    have hSge : ∀ t, 0 ≤ t → Sinf ≤ S (t₀ + t) := fun t ht =>
      le_of_tendsto hSl (eventually_atTop.2 ⟨t, fun s hs => hanti ht (ht.trans hs) hs⟩)
    have hmono := MathlibExt.Biology.Epidemiology.SIR.monotoneOn_Ici_of_hasDerivAt
      (f := fun t => I (t₀ + t)) (a := 0) hsol.hasDerivAt_infected (fun t ht => by
        have h1 := hSge t ht.le
        have h2 := (hpos (t₀ + t) (by linarith)).2
        have h3 : γ < β * Sinf := by rwa [div_lt_iff₀ hβ, mul_comm] at hlt
        have h4 : 0 ≤ β * S (t₀ + t) - γ := by nlinarith
        have h5 : 0 ≤ (β * S (t₀ + t) - γ) * I (t₀ + t) := mul_nonneg h4 h2.le
        simp only [div_one]
        linarith)
    have := ge_of_tendsto hIl (eventually_atTop.2 ⟨0, fun t ht => hmono self_mem_Ici ht ht⟩)
    linarith
  -- `x ↦ Φ_{R₀}(x, 0)` is strictly decreasing on `(0, S_herd]`.
  have hstrict : StrictAntiOn (fun x => firstIntegral (β / γ) x 0) (Ioc 0 (herdImmunity β γ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 _)
      ((continuousOn_id.add continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_log.mono fun x hx => hx.1.ne'))) fun x hx => ?_
    rw [interior_Ioc] at hx
    have hd : HasDerivAt (fun x => firstIntegral (β / γ) x 0) (1 - (β / γ)⁻¹ * x⁻¹) x :=
      ((hasDerivAt_id' x).add_const 0).sub ((hasDerivAt_log hx.1.ne').const_mul (β / γ)⁻¹)
    rw [hd.deriv, inv_div]
    have : 1 < γ / β * x⁻¹ := by
      rw [← div_eq_mul_inv, one_lt_div hx.1]
      exact hx.2
    linarith
  refine ⟨Sinf, hSl', hIl', ⟨hSinf, hle⟩, hΦ, fun x hx hxe => ?_⟩
  exact hstrict.injOn hx ⟨hSinf, hle⟩ (hxe.trans hΦ.symm)

section BangBang

variable {α T D : ℝ}

private theorem bangBang_eqOn_before : EqOn (bangBang α T (T + D)) (fun _ => 1) (Ioo 0 T) :=
  fun _ hx => bangBang_of_notMem fun h => (not_le.2 hx.2) h.1

private theorem bangBang_eqOn_window :
    EqOn (bangBang α T (T + D)) (fun _ => α) (Ioo T (T + D)) :=
  fun _ hx => bangBang_of_mem (Ioo_subset_Ico_self hx)

private theorem bangBang_eq_one_after {t : ℝ} (ht : T + D < t) : bangBang α T (T + D) t = 1 :=
  bangBang_of_notMem fun h => lt_asymm ht h.2

/-- **Positivity under a bang-bang lockdown.** If `(S, I)` solves the controlled SIR system
under the bang-bang input `u_{T,T+D}` (`bangBang α T (T + D)`) with `T ≥ 0`, `D ≥ 0`, `S(0) > 0`
and `I(0) > 0`, then `S(t) > 0` and `I(t) > 0` for every `t ≥ 0`. -/
theorem bangBang_pos (h : IsSolution β γ (bangBang α T (T + D)) S I) (hT : 0 ≤ T)
    (hD : 0 ≤ D) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) {t : ℝ} (ht : 0 ≤ t) : 0 < S t ∧ 0 < I t := by
  have h1 : ∀ x ∈ Icc 0 T, 0 < S x ∧ 0 < I x := fun x hx =>
    ⟨(h.pos_of_eqOn le_rfl bangBang_eqOn_before hx).1 hS₀,
      (h.pos_of_eqOn le_rfl bangBang_eqOn_before hx).2 hI₀⟩
  have hT1 := h1 T ⟨hT, le_rfl⟩
  have h2 : ∀ x ∈ Icc T (T + D), 0 < S x ∧ 0 < I x := fun x hx =>
    ⟨(h.pos_of_eqOn hT bangBang_eqOn_window hx).1 hT1.1,
      (h.pos_of_eqOn hT bangBang_eqOn_window hx).2 hT1.2⟩
  rcases le_total t T with htT | htT
  · exact h1 t ⟨ht, htT⟩
  rcases le_total t (T + D) with htD | htD
  · exact h2 t ⟨htT, htD⟩
  have hTD := h2 (T + D) ⟨le_add_of_nonneg_right hD, le_rfl⟩
  have hu : EqOn (bangBang α T (T + D)) (fun _ => 1) (Ioo (T + D) t) :=
    fun _ hx => bangBang_eq_one_after hx.1
  have h0 : 0 ≤ T + D := add_nonneg hT hD
  exact ⟨(h.pos_of_eqOn h0 hu ⟨htD, le_rfl⟩).1 hTD.1, (h.pos_of_eqOn h0 hu ⟨htD, le_rfl⟩).2 hTD.2⟩

/-- **Final susceptible fraction under a bang-bang lockdown.** Let `(S, I)` solve the controlled
SIR system under the bang-bang input `u_{T,T+D}` (`bangBang α T (T + D)`) with `β > 0`, `γ > 0`,
`α ≤ 1`, `T ≥ 0`, `D ≥ 0`, `S(0) > 0` and `I(0) > 0`. Then `S(t)` converges to a limit
`S∞ ∈ (0, S_herd]` (`S_herd = γ / β`), and `S∞` belongs to the attainable final susceptible
fractions `finalSusceptibles β γ α D (S 0) (I 0)`. -/
theorem tendsto_of_bangBang (h : IsSolution β γ (bangBang α T (T + D)) S I) (hβ : 0 < β)
    (hγ : 0 < γ) (hα : α ≤ 1) (hT : 0 ≤ T) (hD : 0 ≤ D) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) :
    ∃ Sinf ∈ finalSusceptibles β γ α D (S 0) (I 0), Tendsto S atTop (𝓝 Sinf) ∧
      Sinf ∈ Ioc 0 (herdImmunity β γ) := by
  have h0 : 0 ≤ T + D := add_nonneg hT hD
  have hp := h.bangBang_pos hT hD hS₀ hI₀ h0
  obtain ⟨Sinf, hSl, -, hmem, -⟩ :=
    h.finalSize_of_eq_one hβ hγ h0 (fun _ ht => bangBang_eq_one_after ht) hp.1 hp.2
  exact ⟨Sinf, ⟨T, hT, _, bangBang_mem_lockdownInputs hα T (T + D), S, I, h, rfl, rfl, hSl⟩,
    hSl, hmem⟩

/-- **Cost of a partial bang-bang lockdown.** Let `(S, I)` solve the controlled SIR system under
the bang-bang input `u_{T,T+D}` (`bangBang α T (T + D)`) with `α ≠ 0`, `β ≠ 0`, `γ ≠ 0`, `T ≥ 0`,
`D ≥ 0`, `S(0) > 0` and `I(0) > 0`. Then, with `R₀ = β / γ` and
`Φ_R(S, I) = S + I - R⁻¹ log S`,
`Φ_{R₀}(S(T+D), I(T+D)) = Φ_{R₀}(S(0), I(0)) + (γ / β) (1/α - 1) log (S(T+D) / S(T))`.
Minimizing this quantity over the onset `T` maximizes the final susceptible fraction.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 4.4, Step 1 (the cost
`j(T)` after Eq. (19b)) (open access as PMC7833531). -/
theorem firstIntegral_bangBang_eq (h : IsSolution β γ (bangBang α T (T + D)) S I) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hT : 0 ≤ T) (hD : 0 ≤ D) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) :
    firstIntegral (β / γ) (S (T + D)) (I (T + D)) =
      firstIntegral (β / γ) (S 0) (I 0) + γ / β * (1 / α - 1) * log (S (T + D) / S T) := by
  have hST := (h.bangBang_pos hT hD hS₀ hI₀ hT).1
  have hSTD := (h.bangBang_pos hT hD hS₀ hI₀ (add_nonneg hT hD)).1
  have h1 := h.firstIntegral_eq_of_eqOn le_rfl bangBang_eqOn_before (mul_one_div_div hβ) hS₀
    ⟨hT, le_rfl⟩
  have hR : β * α / (α * (β / γ)) = γ := by field_simp
  have h2 := h.firstIntegral_eq_of_eqOn hT bangBang_eqOn_window hR hST
    ⟨le_add_of_nonneg_right hD, le_rfl⟩
  rw [log_div hSTD.ne' hST.ne']
  simp only [firstIntegral, inv_div, mul_inv] at h1 h2 ⊢
  linear_combination h2 + h1

/-- **Trajectory during a complete lockdown.** If `(S, I)` solves the controlled SIR system under
the bang-bang input `u_{T,T+D}` with `α = 0` (`bangBang 0 T (T + D)`) and `T ≥ 0`, then for every
`t ∈ [T, T+D]`, `S(t) = S(T)` and `I(t) = I(T) e^{-γ (t - T)}`.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 4.4, Step 4 (open access
as PMC7833531). -/
theorem eq_of_complete_lockdown (h : IsSolution β γ (bangBang 0 T (T + D)) S I) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc T (T + D)) : S t = S T ∧ I t = I T * exp (-(γ * (t - T))) := by
  obtain ⟨hS, hI⟩ := h.eq_mul_exp_of_eqOn hT bangBang_eqOn_window ht
  refine ⟨by simpa using hS, ?_⟩
  rw [hI]
  simp only [zero_mul, zero_sub, intervalIntegral.integral_const, smul_eq_mul]
  congr 2
  ring

/-- **The switching function vanishes for a complete lockdown.** If `(S, I)` solves the
controlled SIR system under the bang-bang input `u_{T,T+D}` with `α = 0`
(`bangBang 0 T (T + D)`), `T ≥ 0`, `D ≥ 0` and `I(0) > 0`, then the switching function vanishes:
`ψ(T) = 1 - I(T+D)/I(T) - γ ∫_T^{T+D} I(T+D)/I(t) dt = 0`. Indeed
`I(T+D)/I(t) = e^{-γ (T + D - t)}` on the window, so `I(T+D)/I(T) = e^{-γ D}` and the integral
term is `-(1 - e^{-γ D})`. So for `α = 0` the sign of `ψ` carries no information about the onset;
the source's Step 4 characterizes the optimal onset by `S(T*) = S_herd` instead.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 2, Eq. (4), and Section
4.4, Step 4 (open access as PMC7833531). -/
theorem switchingFunction_eq_zero_of_complete_lockdown
    (h : IsSolution β γ (bangBang 0 T (T + D)) S I) (hT : 0 ≤ T) (hD : 0 ≤ D) (hI₀ : 0 < I 0) :
    switchingFunction γ 0 D I T = 0 := by
  have hIT : 0 < I T := (h.pos_of_eqOn le_rfl bangBang_eqOn_before ⟨hT, le_rfl⟩).2 hI₀
  have hTD : T ≤ T + D := le_add_of_nonneg_right hD
  have hend := (h.eq_of_complete_lockdown hT ⟨hTD, le_rfl⟩).2
  have hratio : EqOn (fun t => I (T + D) / I t) (fun t => exp (γ * (t - (T + D))))
      (uIcc T (T + D)) := by
    intro t ht
    rw [uIcc_of_le hTD] at ht
    simp only
    rw [hend, (h.eq_of_complete_lockdown hT ht).2, mul_div_mul_left _ _ hIT.ne', ← exp_sub]
    congr 1
    ring
  have hint : ∫ t in T..T + D, γ * exp (γ * (t - (T + D))) = 1 - exp (-(γ * D)) := by
    have hc : Continuous fun t => γ * exp (γ * (t - (T + D))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => exp (γ * (t - (T + D))))
      (fun t _ => (((hasDerivAt_id' t).sub_const (T + D)).const_mul γ).exp.congr_deriv
        (by ring)) (hc.intervalIntegrable _ _)]
    rw [sub_self, mul_zero, exp_zero, sub_add_cancel_left, mul_neg]
  unfold switchingFunction
  rw [intervalIntegral.integral_congr hratio, mul_assoc, ← intervalIntegral.integral_const_mul,
    hint, hend, mul_div_cancel_left₀ _ hIT.ne', add_sub_cancel_left]
  ring

/-- **Cost of a complete bang-bang lockdown.** If `(S, I)` solves the controlled SIR system under
the bang-bang input `u_{T,T+D}` with `α = 0` (`bangBang 0 T (T + D)`), `β ≠ 0`, `T ≥ 0`, `D ≥ 0`
and `S(0) > 0`, then, with `R₀ = β / γ` and `Φ_R(S, I) = S + I - R⁻¹ log S`,
`Φ_{R₀}(S(T+D), I(T+D)) = Φ_{R₀}(S(0), I(0)) - (1 - e^{-γ D}) I(T)`.
Minimizing this quantity over the onset `T` amounts to maximizing `I(T)` along the uncontrolled
trajectory.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 4.4, Step 4 (the cost
`j(T) = (e^{-γ D} - 1) I(T) + c₀`) (open access as PMC7833531). -/
theorem firstIntegral_complete_lockdown_eq (h : IsSolution β γ (bangBang 0 T (T + D)) S I)
    (hβ : β ≠ 0) (hT : 0 ≤ T) (hD : 0 ≤ D) (hS₀ : 0 < S 0) :
    firstIntegral (β / γ) (S (T + D)) (I (T + D)) =
      firstIntegral (β / γ) (S 0) (I 0) - (1 - exp (-(γ * D))) * I T := by
  obtain ⟨hS, hI⟩ := h.eq_of_complete_lockdown hT ⟨le_add_of_nonneg_right hD, le_rfl⟩
  have h1 := h.firstIntegral_eq_of_eqOn le_rfl bangBang_eqOn_before (mul_one_div_div hβ) hS₀
    ⟨hT, le_rfl⟩
  rw [add_sub_cancel_left] at hI
  rw [hS, hI, ← h1]
  simp only [firstIntegral]
  ring

end BangBang

end IsSolution

end Domains.Biology.Epidemiology.FiniteDurationLockdown
