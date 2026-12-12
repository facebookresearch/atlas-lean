/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIR
public import Domains.Biology.Epidemiology.EulerLotka
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The coalescent rate under SIR epidemic dynamics

A pathogen spreads in a large host population with prevalence `I` (the number of infected hosts)
and incidence `f` (new infections per unit time). Time runs backwards from the moment of
sampling, and `A` sampled lineages are ancestral to the sample. Every transmission links an
infector to an infectee and merges two sampled lineages exactly when both hosts carry one, so,
choosing the pair uniformly among the infected hosts, lineages coalesce at the rate

`λ_A = f · C(A, 2) / C(I, 2)`,

which for `I ≫ 1` is close to `C(A, 2) · 2 f / I²`. For the SIR model with susceptible fraction
`S`, transmission rate `β` and incidence `f = β S I`, the approximate rate is
`C(A, 2) · 2 β S / I`: the Kingman rate `C(A, 2) / Nₑ` with effective population size
`Nₑ = I / (2 β S)`.

## Main definitions

* `pairCount x = x (x - 1) / 2`, the number of unordered pairs in a population of size `x`,
  written for a real `x` so that it applies to a prevalence.
* `coalescenceRate f A I`, the rate `f · C(A, 2) / C(I, 2)`.
* `approxCoalescenceRate f A I`, its large-prevalence form `C(A, 2) · 2 f / I²`.
* `effectivePopulationSize β S I = I / (2 β S)`, the size at which the Kingman coalescent has
  the same rate.

## Main results

* `coalescenceRate_eq_approx_mul` and `tendsto_coalescenceRate_div_approx`: the exact rate is
  the approximate one times `I / (I - 1)`, and the two agree in the limit of large prevalence.
* `approxCoalescenceRate_sir`: at the SIR incidence `f = β S I` the approximate rate is
  `C(A, 2) · 2 β S / I`.
* `approxCoalescenceRate_sir_eq_kingman`: that rate is the Kingman rate of
  `effectivePopulationSize β S I`, which at `S = 1` is `I / (2 β)`.
* `kingmanRate_expGrowth`: under exponential growth `N(t) = N₀ e^{-r t}` backwards in time the
  Kingman rate is `C(A, 2) e^{r t} / N₀`.
* `coalescence_rate_under_sir_dynamics`: all of the above along a solution of the
  Kermack–McKendrick system of unit population size, together with the reproduction number
  `R = 1 + r D` of an exponential generation interval of mean `D`
  (`MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber_expMeasure`).

## References

* E. M. Volz, K. Koelle and T. Bedford, "Viral phylodynamics", *PLoS Computational Biology* 9(3)
  (2013) e1002947, <https://doi.org/10.1371/journal.pcbi.1002947>, Methods, "Coalescent Theory
  and Phylodynamics", subsections "Effective population size" and "Compartmental models".
* J. Wallinga and M. Lipsitch, "How generation intervals shape the relationship between growth
  rates and reproductive numbers", *Proceedings of the Royal Society B* 274 (2007), 599–604,
  eq. 3.1, for `R = 1 + r D`.
-/

open Filter ProbabilityTheory Real
open scoped Topology

@[expose] public section

namespace Domains.Biology.Epidemiology.EpidemicCoalescent

open MathlibExt.Biology.Epidemiology.SIR (IsSolution)
open MathlibExt.Biology.Epidemiology.EulerLotka (reproductionNumber
  reproductionNumber_expMeasure)

/-- **Unordered pairs of a population of size `x`**, `C(x, 2) = x (x - 1) / 2`. The argument is
real because it is applied to a prevalence; at a natural number `n` it is `n.choose 2`.

Source: E. M. Volz, K. Koelle and T. Bedford, *PLoS Comput. Biol.* 9(3) (2013) e1002947,
Methods, "Coalescent Theory and Phylodynamics" (the binomial coefficients of the coalescence
rate). -/
noncomputable def pairCount (x : ℝ) : ℝ := x * (x - 1) / 2

/-- **Coalescence rate of `A` ancestral lineages**, `λ_A = f · C(A, 2) / C(I, 2)`, at incidence
`f` and prevalence `I`: transmissions happen at rate `f`, and a transmission merges two of the
`A` sampled lineages when both hosts it involves carry one, which has probability
`C(A, 2) / C(I, 2)` for a pair drawn uniformly from the `I` infected hosts.

Source: E. M. Volz, K. Koelle and T. Bedford, *PLoS Comput. Biol.* 9(3) (2013) e1002947,
Methods, "Coalescent Theory and Phylodynamics". -/
noncomputable def coalescenceRate (f A I : ℝ) : ℝ := f * (pairCount A / pairCount I)

/-- **Large-prevalence form of the coalescence rate**, `C(A, 2) · 2 f / I²`, which replaces
`C(I, 2)` by `I² / 2`.

Source: E. M. Volz, K. Koelle and T. Bedford, *PLoS Comput. Biol.* 9(3) (2013) e1002947,
Methods, "Coalescent Theory and Phylodynamics" (the rate for `I ≫ 1`). -/
noncomputable def approxCoalescenceRate (f A I : ℝ) : ℝ := pairCount A * (2 * f / I ^ 2)

/-- **Effective population size of the epidemic coalescent**, `Nₑ = I / (2 β S)`: the size at
which the Kingman coalescent, whose rate is `C(A, 2) / Nₑ`, has the rate of the SIR coalescent
at susceptible fraction `S`, transmission rate `β` and prevalence `I`.

Source: E. M. Volz, K. Koelle and T. Bedford, *PLoS Comput. Biol.* 9(3) (2013) e1002947,
Methods, subsection "Effective population size". -/
noncomputable def effectivePopulationSize (β S I : ℝ) : ℝ := I / (2 * β * S)

/-- A prevalence other than `0` and `1` leaves `C(I, 2)` nonzero. -/
theorem pairCount_ne_zero {I : ℝ} (hI0 : I ≠ 0) (hI1 : I ≠ 1) : pairCount I ≠ 0 := by
  have h : I - 1 ≠ 0 := sub_ne_zero.2 hI1
  simpa [pairCount, div_eq_zero_iff] using mul_ne_zero hI0 h

/-- **The coalescence rate in closed form**, `λ_A = C(A, 2) · 2 f / (I (I - 1))`.

Source: E. M. Volz, K. Koelle and T. Bedford, *PLoS Comput. Biol.* 9(3) (2013) e1002947,
Methods, "Coalescent Theory and Phylodynamics". -/
theorem coalescenceRate_eq (f A : ℝ) {I : ℝ} (hI0 : I ≠ 0) (hI1 : I ≠ 1) :
    coalescenceRate f A I = pairCount A * (2 * f / (I * (I - 1))) := by
  have h : I - 1 ≠ 0 := sub_ne_zero.2 hI1
  unfold coalescenceRate pairCount
  field_simp

/-- **The exact rate is the large-prevalence rate times `I / (I - 1)`.**

Source: E. M. Volz, K. Koelle and T. Bedford, *PLoS Comput. Biol.* 9(3) (2013) e1002947,
Methods, "Coalescent Theory and Phylodynamics" (the approximation for `I ≫ 1`). -/
theorem coalescenceRate_eq_approx_mul (f A : ℝ) {I : ℝ} (hI0 : I ≠ 0) (hI1 : I ≠ 1) :
    coalescenceRate f A I = approxCoalescenceRate f A I * (I / (I - 1)) := by
  have h : I - 1 ≠ 0 := sub_ne_zero.2 hI1
  rw [coalescenceRate_eq f A hI0 hI1, approxCoalescenceRate]
  field_simp

/-- **The large-prevalence rate is the rate in the limit of large prevalence**: the two differ by
the factor `I / (I - 1)`, which tends to `1`.

Source: E. M. Volz, K. Koelle and T. Bedford, *PLoS Comput. Biol.* 9(3) (2013) e1002947,
Methods, "Coalescent Theory and Phylodynamics" (the approximation for `I ≫ 1`). -/
theorem tendsto_coalescenceRate_div_approx {f A : ℝ} (hf : f ≠ 0) (hA : pairCount A ≠ 0) :
    Tendsto (fun I : ℝ => coalescenceRate f A I / approxCoalescenceRate f A I) atTop (𝓝 1) := by
  have hsub : Tendsto (fun I : ℝ => I - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_id
  have hinv : Tendsto (fun I : ℝ => (I - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsub
  have hlim : Tendsto (fun I : ℝ => 1 + (I - 1)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with I hI
  have hI0 : I ≠ 0 := by positivity
  have hI1 : I ≠ 1 := by linarith
  have h : I - 1 ≠ 0 := sub_ne_zero.2 hI1
  have happrox : approxCoalescenceRate f A I ≠ 0 := by
    have : (2 : ℝ) * f / I ^ 2 ≠ 0 := by
      simp [div_eq_zero_iff, hf, pow_eq_zero_iff, hI0]
    exact mul_ne_zero hA this
  rw [coalescenceRate_eq_approx_mul f A hI0 hI1, mul_comm, mul_div_assoc,
    div_self happrox, mul_one]
  field_simp
  ring

/-- **The SIR coalescent rate.** At the frequency-dependent incidence `f = β S I` the
large-prevalence rate is `C(A, 2) · 2 β S / I`.

Source: E. M. Volz, K. Koelle and T. Bedford, *PLoS Comput. Biol.* 9(3) (2013) e1002947,
Methods, subsection "Compartmental models". -/
theorem approxCoalescenceRate_sir (β S A : ℝ) {I : ℝ} (hI : I ≠ 0) :
    approxCoalescenceRate (β * S * I) A I = pairCount A * (2 * β * S / I) := by
  unfold approxCoalescenceRate
  field_simp

/-- **The SIR coalescent is a time-changed Kingman coalescent.** The rate
`C(A, 2) · 2 β S / I` is the Kingman rate `C(A, 2) / Nₑ` of the effective population size
`Nₑ = I / (2 β S)`.

Source: E. M. Volz, K. Koelle and T. Bedford, *PLoS Comput. Biol.* 9(3) (2013) e1002947,
Methods, subsection "Effective population size". -/
theorem approxCoalescenceRate_sir_eq_kingman (A : ℝ) {β S I : ℝ} (hI : I ≠ 0)
    (hβ : β ≠ 0) (hS : S ≠ 0) :
    approxCoalescenceRate (β * S * I) A I = pairCount A / effectivePopulationSize β S I := by
  rw [approxCoalescenceRate_sir β S A hI, effectivePopulationSize]
  field_simp

/-- **Early in an epidemic the effective size is proportional to the prevalence.** At
susceptible fraction `S = 1`, `Nₑ = I / (2 β)`.

Source: E. M. Volz, K. Koelle and T. Bedford, *PLoS Comput. Biol.* 9(3) (2013) e1002947,
Methods, subsection "Effective population size" (`S ≈ 1` during exponential growth). -/
theorem effectivePopulationSize_one (β I : ℝ) : effectivePopulationSize β 1 I = I / (2 * β) := by
  simp [effectivePopulationSize]

/-- **Exponential growth gives star-like genealogies.** With `N(t) = N₀ e^{-r t}`, time running
backwards from sampling, the Kingman rate at time `t` is `C(A, 2) e^{r t} / N₀`: it is small near
the sampling time, so external branches are long relative to the branches near the root.

Source: E. M. Volz, K. Koelle and T. Bedford, *PLoS Comput. Biol.* 9(3) (2013) e1002947,
Methods, "Coalescent Theory and Phylodynamics" (exponential growth). -/
theorem kingmanRate_expGrowth (A r t : ℝ) {N₀ : ℝ} (hN₀ : N₀ ≠ 0) :
    pairCount A / (N₀ * exp (-(r * t))) = pairCount A * exp (r * t) / N₀ := by
  have hexp : exp (r * t) ≠ 0 := (exp_pos _).ne'
  rw [exp_neg]
  field_simp

/-- **The incidence of a unit-size Kermack–McKendrick solution.** Along a solution with
population size `1`, susceptibles are depleted at the incidence `β S I`, so `f = β S I` is the
rate the coalescent rate uses.

Source: E. M. Volz, K. Koelle and T. Bedford, *PLoS Comput. Biol.* 9(3) (2013) e1002947,
Methods, subsection "Compartmental models" (`f = β S I`). -/
theorem hasDerivAt_susceptible_unit {β γ : ℝ} {S I R : ℝ → ℝ} (h : IsSolution β γ 1 S I R)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivAt S (-(β * S t * I t)) t := by
  simpa using h.hasDerivAt_susceptible t ht

/-- **The coalescent rate under SIR epidemic dynamics.** Along a solution `(S, I, R)` of the
Kermack–McKendrick system of unit population size, at a time `t ≥ 0` where the prevalence is
neither `0` nor `1`:

* susceptibles are depleted at the incidence `f = β S I`;
* the coalescence rate of `A` lineages is the large-prevalence rate times `I / (I - 1)`, and the
  two agree in the limit of large prevalence;
* the large-prevalence rate is the Kingman rate of the effective population size
  `Nₑ = I / (2 β S)`, which at susceptible fraction `1` is `I / (2 β)`;
* under exponential growth `N(t) = N₀ e^{-r t}` backwards in time the Kingman rate is
  `C(A, 2) e^{r t} / N₀`;
* an exponential generation interval of mean `D` turns a growth rate `r` with `r D > -1` into
  the reproduction number `R = 1 + r D`.

Source: E. M. Volz, K. Koelle and T. Bedford, "Viral phylodynamics", *PLoS Computational
Biology* 9(3) (2013) e1002947, https://doi.org/10.1371/journal.pcbi.1002947, Methods,
"Coalescent Theory and Phylodynamics", subsections "Effective population size" and
"Compartmental models"; J. Wallinga and M. Lipsitch, *Proc. R. Soc. B* 274 (2007), 599–604,
eq. 3.1, for `R = 1 + r D`. -/
theorem coalescence_rate_under_sir_dynamics {β γ A N₀ r D : ℝ} {S I R : ℝ → ℝ}
    (hsol : IsSolution β γ 1 S I R) {t : ℝ} (ht : 0 ≤ t)
    (hI0 : I t ≠ 0) (hI1 : I t ≠ 1) (hβ : β ≠ 0) (hS : S t ≠ 0) (hA : pairCount A ≠ 0)
    (hN₀ : N₀ ≠ 0) (hD : 0 < D) (hr : -1 < r * D) :
    HasDerivAt S (-(β * S t * I t)) t ∧
      coalescenceRate (β * S t * I t) A (I t) =
        approxCoalescenceRate (β * S t * I t) A (I t) * (I t / (I t - 1)) ∧
      Tendsto (fun J : ℝ => coalescenceRate (β * S t * I t) A J /
        approxCoalescenceRate (β * S t * I t) A J) atTop (𝓝 1) ∧
      approxCoalescenceRate (β * S t * I t) A (I t) =
        pairCount A / effectivePopulationSize β (S t) (I t) ∧
      effectivePopulationSize β 1 (I t) = I t / (2 * β) ∧
      pairCount A / (N₀ * exp (-(r * t))) = pairCount A * exp (r * t) / N₀ ∧
      reproductionNumber (expMeasure D⁻¹) r = 1 + r * D := by
  refine ⟨hasDerivAt_susceptible_unit hsol ht,
    coalescenceRate_eq_approx_mul _ A hI0 hI1,
    tendsto_coalescenceRate_div_approx (by simp [hβ, hS, hI0]) hA,
    approxCoalescenceRate_sir_eq_kingman A hI0 hβ hS,
    effectivePopulationSize_one β (I t),
    kingmanRate_expGrowth A r t hN₀,
    reproductionNumber_expMeasure hD hr⟩

end Domains.Biology.Epidemiology.EpidemicCoalescent
