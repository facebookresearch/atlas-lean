/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Cumulative hazard model of infection prevalence by age

The catalytic model of R. M. G. J. Houben and P. J. Dodd, *The global burden of latent
tuberculosis infection: a re-estimation using mathematical modelling*, PLoS Medicine 13 (2016),
e1002152 (doi:10.1371/journal.pmed.1002152), Methods, and its supporting information S1 Text,
“Modelling LTBI burden given ARI” and “Uncertainty in ARI estimates from TST surveys”.

## Model

Calendar time is in years. The annual hazard of infection `λ = hazard : ℝ → ℝ`, the force of
infection per person-year, acts at time `u` on every uninfected individual of a population. In the
model's setting `λ ≥ 0` is locally integrable, everyone is uninfected at birth, infection is
lifelong (no clearance), and mortality and migration do not depend on infection status. The
cumulative hazard over `[s, t]` is the interval integral `H(s, t) = ∫ u in s..t, λ u`. A person of
age `a ≥ 0` at time `T` was born at `T - a`, and the probability that they have ever been infected
is `P(a, T) = 1 - exp (-H(T - a, T))`, `probEverInfected hazard a T`. If `N(a, T)` is the
population of age `a` at time `T`, the population prevalence is
`π(T) = ∫ P(a, T) N(a, T) da / ∫ N(a, T) da` over the ages `a ≥ 0`, a sum over single-year age
groups in practice.

`probEverInfected` is read for every real hazard, age and time; the results state the
hypotheses they use. The probabilistic reading of `P(a, T)` is a theorem here: if the time of a
person's first infection has hazard `λ` from birth and is independent of the time at which they
die or emigrate, `P(a, T)` is the probability that a person alive at `T` has been infected
(`prob_infected`), and such an infection time exists for every hazard `λ ≥ 0`
(`exists_infectionTime`).

## Main definitions

* `probEverInfected hazard a T`: the probability `P(a, T) = 1 - exp (-H(T - a, T))` of having ever
  been infected, at age `a` and time `T`.

## Main results

* `age_monotonicity`: `P(·, T)` is monotone in age; `P(a, T) < P(a', T)` if and only if
  `H(T - a', T - a) > 0`; it has a plateau exactly over a stretch of zero hazard; and it is
  strictly increasing on a set of ages `I` if and only if `H(T - a', T - a) > 0` for all `a < a'`
  in `I`.
* `constant_hazard`: for a hazard constant equal to `c`, `P(a, T) = 1 - e^{-c a}` and
  `c = -ln (1 - P(a, T)) / a` for `a > 0`.
* `annual_risk`: the annual risk of infection `r(u) = 1 - exp (-H(u, u + 1))` is the fraction of
  those uninfected at `u`, in every cohort, who are infected by `u + 1`; it is `1 - e^{-c}` in a
  year of constant hazard `c`, and `c - c ^ 2 / 2 ≤ 1 - e^{-c} ≤ c` for `c ≥ 0`, with
  `1 - e^{-c} ∼ c` as `c → 0`.
* `population_prevalence`: the population prevalence, as an integral over ages or as a finite sum,
  lies in `[0, 1)`.
* `prob_infected`: in the probability model, the survival of the uninfected state is
  `exp (-H(T - a, t))`, the probability that a person alive at `T` has been infected is `P(a, T)`,
  and the probability of infection within a year for someone uninfected at its start is
  `1 - exp (-H(u, u + 1))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped Topology

namespace Domains.Biology.Epidemiology.CumulativeHazardPrevalence

/-- **Cumulative hazard model of infection prevalence by age.** For an annual hazard of
infection `λ = hazard` (the force of infection, per person-year, acting at calendar time `u` on
every uninfected individual), with cumulative hazard `H(s, t) = ∫ u in s..t, λ u` over `[s, t]`,
the probability that a person of age `a` at time `T`, born at `T - a`, has ever been infected is

`probEverInfected hazard a T = P(a, T) = 1 - exp (-H(T - a, T))`.

The formula is read for every real hazard, age and time, with the Bochner interval integral,
which is `0` when `λ` is not integrable over the interval. In the model's setting `λ ≥ 0` is
locally integrable and `a ≥ 0`, everyone is uninfected at birth, infection is lifelong, and
mortality and migration do not depend on infection status. Then `0 ≤ P(a, T) < 1`
(`probEverInfected_nonneg`, `probEverInfected_lt_one`), `P(0, T) = 0` (`probEverInfected_zero`)
and `P(·, T)` is continuous (`continuous_probEverInfected`). `prob_infected` shows that `P(a, T)`
is the probability that a person alive at `T` has been infected when the time of their first
infection has hazard `λ` from birth and is independent of the time at which they die or
emigrate.

R. M. G. J. Houben and P. J. Dodd, PLoS Medicine 13 (2016), e1002152, Methods, and S1 Text,
“Modelling LTBI burden given ARI”. -/
noncomputable def probEverInfected (hazard : ℝ → ℝ) (a T : ℝ) : ℝ :=
  1 - Real.exp (-∫ u in T - a..T, hazard u)

variable {hazard : ℝ → ℝ}

theorem one_sub_probEverInfected (a T : ℝ) :
    1 - probEverInfected hazard a T = Real.exp (-∫ u in T - a..T, hazard u) := by
  simp [probEverInfected]

theorem probEverInfected_zero (T : ℝ) : probEverInfected hazard 0 T = 0 := by
  simp [probEverInfected]

theorem probEverInfected_lt_one (a T : ℝ) : probEverInfected hazard a T < 1 := by
  have := Real.exp_pos (-∫ u in T - a..T, hazard u)
  rw [probEverInfected]
  linarith

theorem probEverInfected_nonneg (hnonneg : ∀ u, 0 ≤ hazard u) {a : ℝ} (ha : 0 ≤ a) (T : ℝ) :
    0 ≤ probEverInfected hazard a T := by
  have h : 0 ≤ ∫ u in T - a..T, hazard u :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => hnonneg u
  have := Real.exp_le_one_iff.2 (neg_nonpos.2 h)
  rw [probEverInfected]
  linarith

private theorem intervalIntegrable_of_locallyIntegrable (hloc : LocallyIntegrable hazard)
    (s t : ℝ) :
    IntervalIntegrable hazard volume s t :=
  (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

theorem continuous_probEverInfected (hloc : LocallyIntegrable hazard) (T : ℝ) :
    Continuous fun a => probEverInfected hazard a T := by
  have h : Continuous fun a => ∫ u in T..T - a, hazard u :=
    (intervalIntegral.continuous_primitive (intervalIntegrable_of_locallyIntegrable hloc) T).comp
      (continuous_const.sub continuous_id)
  have h' : (fun a => probEverInfected hazard a T) =
      fun a => 1 - Real.exp (∫ u in T..T - a, hazard u) := by
    funext a
    rw [probEverInfected, intervalIntegral.integral_symm, neg_neg]
  rw [h']
  exact continuous_const.sub (Real.continuous_exp.comp h)

-- The increment of `P(·, T)` between the ages `a` and `a'`: the cohort of age `a'` is exposed
-- over `[T - a', T - a]` as well.
theorem probEverInfected_sub (hloc : LocallyIntegrable hazard) (a a' T : ℝ) :
    probEverInfected hazard a' T - probEverInfected hazard a T =
      Real.exp (-∫ u in T - a..T, hazard u) * (1 - Real.exp (-∫ u in T - a'..T - a, hazard u)) := by
  have hsplit : ∫ u in T - a'..T, hazard u =
      (∫ u in T - a'..T - a, hazard u) + ∫ u in T - a..T, hazard u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_locallyIntegrable hloc _ _)
      (intervalIntegrable_of_locallyIntegrable hloc _ _)).symm
  rw [probEverInfected, probEverInfected, hsplit, neg_add, Real.exp_add]
  ring

theorem probEverInfected_lt_iff (hloc : LocallyIntegrable hazard) (a a' T : ℝ) :
    probEverInfected hazard a T < probEverInfected hazard a' T ↔
      0 < ∫ u in T - a'..T - a, hazard u := by
  rw [← sub_pos, probEverInfected_sub hloc, mul_pos_iff_of_pos_left (Real.exp_pos _), sub_pos,
    Real.exp_lt_one_iff, neg_lt_zero]

theorem probEverInfected_eq_iff (hloc : LocallyIntegrable hazard) (a a' T : ℝ) :
    probEverInfected hazard a T = probEverInfected hazard a' T ↔
      ∫ u in T - a'..T - a, hazard u = 0 := by
  rw [eq_comm, ← sub_eq_zero, probEverInfected_sub hloc, mul_eq_zero, sub_eq_zero]
  simp only [(Real.exp_pos _).ne', false_or]
  rw [eq_comm, Real.exp_eq_one_iff, neg_eq_zero]

theorem monotone_probEverInfected (hnonneg : ∀ u, 0 ≤ hazard u) (hloc : LocallyIntegrable hazard)
    (T : ℝ) : Monotone fun a => probEverInfected hazard a T := by
  intro a a' haa'
  have h : 0 ≤ ∫ u in T - a'..T - a, hazard u :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => hnonneg u
  have hsub := probEverInfected_sub hloc a a' T
  have h1 : 0 ≤ 1 - Real.exp (-∫ u in T - a'..T - a, hazard u) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 h))
  have h2 := mul_nonneg (Real.exp_pos (-∫ u in T - a..T, hazard u)).le h1
  simp only
  linarith

/-- **Infection prevalence rises with age.** Let the hazard `λ = hazard` be nonnegative and
locally integrable, and let `P(a, T) = probEverInfected λ a T = 1 - exp (-H(T - a, T))`, with
`H(s, t) = ∫ u in s..t, λ u`. For a fixed time `T`:

* `a ↦ P(a, T)` is monotone (nondecreasing), as a function of every real `a`, ages `a ≥ 0`
  included;
* for all ages `a` and `a'`, `P(a, T) < P(a', T)` if and only if `H(T - a', T - a) > 0`: the
  hazard has positive integral over the extra calendar interval `[T - a', T - a]` to which the
  cohort of age `a'` was exposed (for `a' ≤ a` both sides are false);
* for `a ≤ a'`, `P(a, T) = P(a', T)` if and only if `λ = 0` almost everywhere on
  `(T - a', T - a]`: a stretch of zero hazard gives a plateau, whatever the hazard elsewhere;
* for every set `I` of ages, an age interval in particular, `P(·, T)` is strictly increasing on
  `I` if and only if `H(T - a', T - a) > 0` for all `a < a'` in `I`.

The model is that of R. M. G. J. Houben and P. J. Dodd, PLoS Medicine 13 (2016), e1002152,
Methods, and S1 Text, “Modelling LTBI burden given ARI”. -/
theorem age_monotonicity (hnonneg : ∀ u, 0 ≤ hazard u) (hloc : LocallyIntegrable hazard)
    (T : ℝ) :
    Monotone (fun a => probEverInfected hazard a T) ∧
      (∀ a a', probEverInfected hazard a T < probEverInfected hazard a' T ↔
        0 < ∫ u in T - a'..T - a, hazard u) ∧
      (∀ a a', a ≤ a' → (probEverInfected hazard a T = probEverInfected hazard a' T ↔
        hazard =ᵐ[volume.restrict (Ioc (T - a') (T - a))] 0)) ∧
      ∀ I : Set ℝ, StrictMonoOn (fun a => probEverInfected hazard a T) I ↔
        ∀ a ∈ I, ∀ a' ∈ I, a < a' → 0 < ∫ u in T - a'..T - a, hazard u := by
  refine ⟨monotone_probEverInfected hnonneg hloc T, fun a a' => probEverInfected_lt_iff hloc a a' T,
    fun a a' haa' => ?_, fun I => ?_⟩
  · rw [probEverInfected_eq_iff hloc,
      intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by linarith)
        (ae_of_all _ hnonneg) (intervalIntegrable_of_locallyIntegrable hloc _ _)]
  · simp only [StrictMonoOn, probEverInfected_lt_iff hloc]

/-- **Constant hazard and its inversion.** If the hazard is constant, `λ u = c`, on the calendar
interval `[T - a, T]` of the life of a person of age `a ≥ 0` at time `T` (in particular if
`λ ≡ c`), then `P(a, T) = probEverInfected λ a T = 1 - e^{-c a}`, and, if `a > 0`,
`c = -ln (1 - P(a, T)) / a`. The inversion estimates a constant hazard from the proportion
infected at age `a`, as from a tuberculin skin test survey of children of mean age `a`.

R. M. G. J. Houben and P. J. Dodd, PLoS Medicine 13 (2016), e1002152, S1 Text, “Uncertainty in
ARI estimates from TST surveys”, where the probability of infection at age `a` under a constant
force of infection `λ` is `1 - e^{-λ a}`. -/
theorem constant_hazard {c a T : ℝ} (ha : 0 ≤ a) (hc : ∀ u ∈ Icc (T - a) T, hazard u = c) :
    probEverInfected hazard a T = 1 - Real.exp (-(c * a)) ∧
      (0 < a → c = -Real.log (1 - probEverInfected hazard a T) / a) := by
  have hint : ∫ u in T - a..T, hazard u = c * a := by
    rw [intervalIntegral.integral_congr (g := fun _ => c), intervalIntegral.integral_const,
      smul_eq_mul]
    · ring
    · intro u hu
      rw [uIcc_of_le (by linarith)] at hu
      exact hc u hu
  have hP : probEverInfected hazard a T = 1 - Real.exp (-(c * a)) := by
    rw [probEverInfected, hint]
  refine ⟨hP, fun ha' => ?_⟩
  rw [hP, sub_sub_cancel, Real.log_exp, neg_neg, mul_div_assoc, div_self ha'.ne', mul_one]

-- `1 - e^{-c} ≥ c - c ^ 2 / 2` for `c ≥ 0`.
private theorem sub_sq_div_two_le_one_sub_exp_neg {c : ℝ} (hc : 0 ≤ c) :
    c - c ^ 2 / 2 ≤ 1 - Real.exp (-c) := by
  -- `g c = c - c ^ 2 / 2 - (1 - e^{-c})` vanishes at `0` and is antitone on `[0, ∞)`.
  let g : ℝ → ℝ := fun x => x - x ^ 2 / 2 - (1 - Real.exp (-x))
  have hg : ∀ x, HasDerivAt g (1 - x - Real.exp (-x)) x := by
    intro x
    have h := ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).sub
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_neg x).exp)
    refine h.congr_deriv ?_
    norm_num
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.2 fun x => (hg x).continuousAt).continuousOn
    · exact fun x _ => (hg x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hg x).deriv]
      linarith [Real.add_one_le_exp (-x)]
  have h0 : g 0 = 0 := by simp [g]
  have := hanti self_mem_Ici hc hc
  simp only [g] at this h0
  linarith

/-- **Annual risk of infection.** Let the hazard `λ = hazard` be locally integrable, let
`P(a, T) = probEverInfected λ a T`, and let `H(s, t) = ∫ v in s..t, λ v`. For the year
`[u, u + 1]`:

* for every age `x`, among the cohort of age `x` at time `u` (born at `u - x`), the fraction of
  those uninfected at `u` who are infected by `u + 1` is
  `(P(x + 1, u + 1) - P(x, u)) / (1 - P(x, u)) = 1 - exp (-H(u, u + 1))`, the same for every
  cohort: this is the annual risk of infection `r(u)`;
* in a year of constant hazard, `λ v = c` for `v ∈ [u, u + 1]`, `r(u) = 1 - e^{-c}`;
* for every `c ≥ 0`, `c - c ^ 2 / 2 ≤ 1 - e^{-c} ≤ c`, and `1 - e^{-c} ∼ c` as `c → 0`
  (`Asymptotics.IsEquivalent`): `r ≈ λ` when `λ` is small, with an error of at most `λ ^ 2 / 2`.

The model is that of R. M. G. J. Houben and P. J. Dodd, PLoS Medicine 13 (2016), e1002152,
Methods, and S1 Text, “Modelling LTBI burden given ARI”, which uses the approximation
`1 - e^{-λ a} ≈ λ a` in “Uncertainty in ARI estimates from TST surveys”. -/
theorem annual_risk (hloc : LocallyIntegrable hazard) (u : ℝ) :
    (∀ x, (probEverInfected hazard (x + 1) (u + 1) - probEverInfected hazard x u) /
        (1 - probEverInfected hazard x u) = 1 - Real.exp (-∫ v in u..u + 1, hazard v)) ∧
      (∀ c, (∀ v ∈ Icc u (u + 1), hazard v = c) →
        1 - Real.exp (-∫ v in u..u + 1, hazard v) = 1 - Real.exp (-c)) ∧
      (∀ c, 0 ≤ c → c - c ^ 2 / 2 ≤ 1 - Real.exp (-c) ∧ 1 - Real.exp (-c) ≤ c) ∧
      (fun c => 1 - Real.exp (-c)) ~[𝓝 0] id := by
  refine ⟨fun x => ?_, fun c hc => ?_, fun c hc => ⟨sub_sq_div_two_le_one_sub_exp_neg hc, ?_⟩, ?_⟩
  · have hsplit : ∫ v in u - x..u + 1, hazard v =
        (∫ v in u - x..u, hazard v) + ∫ v in u..u + 1, hazard v :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_locallyIntegrable hloc _ _)
        (intervalIntegrable_of_locallyIntegrable hloc _ _)).symm
    have he : u + 1 - (x + 1) = u - x := by ring
    rw [one_sub_probEverInfected, probEverInfected, probEverInfected, he, hsplit, neg_add,
      Real.exp_add]
    field_simp
    ring
  · rw [intervalIntegral.integral_congr (g := fun _ => c), intervalIntegral.integral_const,
      smul_eq_mul, add_sub_cancel_left, one_mul]
    intro v hv
    rw [uIcc_of_le (by linarith)] at hv
    exact hc v hv
  · linarith [Real.one_sub_le_exp_neg c]
  · -- `1 - e^{-c}` has derivative `1` at `0` and vanishes there.
    have h : HasDerivAt (fun c => 1 - Real.exp (-c)) 1 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_neg (0 : ℝ)).exp) using 1
      simp
    have ho := h.isLittleO
    simp only [neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul, mul_one] at ho
    exact ho

/-- **Population prevalence is a proportion.** Let the hazard `λ = hazard` be nonnegative and
locally integrable, let `P(a, T) = probEverInfected λ a T`, and let `N(a, T)` be the population
of age `a` at time `T`.

* If `N(a, T) ≥ 0` for `a ≥ 0`, and `a ↦ N(a, T)` is integrable over `a ≥ 0` with a positive
  integral, the population prevalence
  `π(T) = (∫ a in Ici 0, P(a, T) N(a, T)) / ∫ a in Ici 0, N(a, T)` satisfies `0 ≤ π(T) < 1`.
* So does its form for a finite set `s` of ages, a sum over single-year age groups in practice,
  `π(T) = (∑ a ∈ s, P(a, T) N(a, T)) / ∑ a ∈ s, N(a, T)`, when every `a ∈ s` has `a ≥ 0` and
  `N(a, T) ≥ 0`, and `∑ a ∈ s, N(a, T) > 0`.

R. M. G. J. Houben and P. J. Dodd, PLoS Medicine 13 (2016), e1002152, Methods, and S1 Text,
“Modelling LTBI burden given ARI”, where the number infected in an age group is the sum of
`P(a, T) N(a, T)` over its ages. -/
theorem population_prevalence (hnonneg : ∀ u, 0 ≤ hazard u) (hloc : LocallyIntegrable hazard)
    (N : ℝ → ℝ → ℝ) (T : ℝ) :
    ((∀ a, 0 ≤ a → 0 ≤ N a T) → IntegrableOn (fun a => N a T) (Ici 0) →
        0 < ∫ a in Ici 0, N a T →
        0 ≤ (∫ a in Ici 0, probEverInfected hazard a T * N a T) / ∫ a in Ici 0, N a T ∧
          (∫ a in Ici 0, probEverInfected hazard a T * N a T) / ∫ a in Ici 0, N a T < 1) ∧
      ∀ s : Finset ℝ, (∀ a ∈ s, 0 ≤ a ∧ 0 ≤ N a T) → 0 < ∑ a ∈ s, N a T →
        0 ≤ (∑ a ∈ s, probEverInfected hazard a T * N a T) / ∑ a ∈ s, N a T ∧
          (∑ a ∈ s, probEverInfected hazard a T * N a T) / ∑ a ∈ s, N a T < 1 := by
  refine ⟨fun hN hNi hpos => ?_, fun s hs hpos => ?_⟩
  · have hP := continuous_probEverInfected hloc T
    have hbound : ∀ᵐ a ∂(volume.restrict (Ici (0 : ℝ))), ‖probEverInfected hazard a T‖ ≤ 1 := by
      refine (ae_restrict_iff' measurableSet_Ici).2 (ae_of_all _ fun a ha => ?_)
      rw [Real.norm_of_nonneg (probEverInfected_nonneg hnonneg ha T)]
      exact (probEverInfected_lt_one a T).le
    have hPNi : IntegrableOn (fun a => probEverInfected hazard a T * N a T) (Ici 0) :=
      Integrable.bdd_mul hNi hP.aestronglyMeasurable hbound
    have hPN : 0 ≤ ∫ a in Ici 0, probEverInfected hazard a T * N a T :=
      setIntegral_nonneg measurableSet_Ici fun a ha =>
        mul_nonneg (probEverInfected_nonneg hnonneg ha T) (hN a ha)
    -- The uninfected part `∫ (1 - P) N` is positive, since `1 - P > 0` and `∫ N > 0`.
    have hQNi : IntegrableOn (fun a => (1 - probEverInfected hazard a T) * N a T) (Ici 0) := by
      have := hNi.sub hPNi
      refine this.congr_fun (fun a _ => ?_) measurableSet_Ici
      simp only [Pi.sub_apply]
      ring
    have hQN : 0 < ∫ a in Ici 0, (1 - probEverInfected hazard a T) * N a T := by
      have hNsupp := (setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ici).2 (ae_of_all _ hN)) hNi).1 hpos
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ici).2 (ae_of_all _ fun a ha =>
          mul_nonneg (sub_nonneg.2 (probEverInfected_lt_one a T).le) (hN a ha))) hQNi).2 ?_
      have hsupp : Function.support (fun a => (1 - probEverInfected hazard a T) * N a T) =
          Function.support (fun a => N a T) := by
        ext a
        simp [(sub_pos.2 (probEverInfected_lt_one (hazard := hazard) a T)).ne']
      rwa [hsupp]
    have hsplit : ∫ a in Ici 0, (1 - probEverInfected hazard a T) * N a T =
        (∫ a in Ici 0, N a T) - ∫ a in Ici 0, probEverInfected hazard a T * N a T := by
      rw [← integral_sub hNi hPNi]
      congr 1
      funext a
      ring
    refine ⟨div_nonneg hPN hpos.le, (div_lt_one hpos).2 ?_⟩
    linarith
  · have hPN : 0 ≤ ∑ a ∈ s, probEverInfected hazard a T * N a T :=
      Finset.sum_nonneg fun a ha =>
        mul_nonneg (probEverInfected_nonneg hnonneg (hs a ha).1 T) (hs a ha).2
    refine ⟨div_nonneg hPN hpos.le, (div_lt_one hpos).2 ?_⟩
    obtain ⟨a₀, ha₀, hpos₀⟩ : ∃ a ∈ s, (0 : ℝ) < N a T := by
      have := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (g := fun a => N a T)
        (by simpa using hpos)
      simpa using this
    refine Finset.sum_lt_sum (fun a ha => ?_) ⟨a₀, ha₀, ?_⟩
    · exact mul_le_of_le_one_left (hs a ha).2 (probEverInfected_lt_one a T).le
    · exact mul_lt_of_lt_one_left hpos₀ (probEverInfected_lt_one a₀ T)

-- A function `S` with `S t = 1 - ∫ u in b..t, λ u * S u` on `[b, T]`, as the uninfected
-- fraction of a cohort born at `b` is, is `exp (-∫ u in b..t, λ u)` there.
private theorem eq_exp_of_volterra {S : ℝ → ℝ} {b T : ℝ} (hbT : b ≤ T)
    (hHi : IntervalIntegrable hazard volume b T)
    (hg : IntervalIntegrable (fun u => hazard u * S u) volume b T)
    (hS : ∀ t ∈ Icc b T, S t = 1 - ∫ u in b..t, hazard u * S u) :
    ∀ t ∈ Icc b T, S t = Real.exp (-∫ u in b..t, hazard u) := by
  have hb : b ∈ uIcc b T := left_mem_uIcc
  have hGac := hg.absolutelyContinuousOnInterval_intervalIntegral hb
  have hHac := hHi.absolutelyContinuousOnInterval_intervalIntegral hb
  -- `exp ∘ H` is absolutely continuous, as `exp` is Lipschitz on the bounded range of `H`.
  obtain ⟨C, hC⟩ := hHac.exists_bound
  obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-C) C) isCompact_Icc
  have hEac : AbsolutelyContinuousOnInterval
      (Real.exp ∘ fun t => ∫ u in b..t, hazard u) b T :=
    hK.comp_absolutelyContinuousOnInterval (fun x hx => abs_le.1 (hC x hx)) hHac
  have h1ac : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) b T :=
    (contDiffOn_const (c := (1 : ℝ))).absolutelyContinuousOnInterval
  have hΦac := (h1ac.sub hGac).mul hEac
  -- Its derivative `-λ S e^H + S e^H λ` vanishes almost everywhere.
  have hderiv : ∀ᵐ x, x ∈ uIcc b T → HasDerivAt
      (((fun _ : ℝ => (1 : ℝ)) - fun t => ∫ u in b..t, hazard u * S u) *
        (Real.exp ∘ fun t => ∫ u in b..t, hazard u)) 0 x := by
    filter_upwards [hg.ae_hasDerivAt_integral, hHi.ae_hasDerivAt_integral] with x hx1 hx2 hx
    have h := ((hasDerivAt_const x (1 : ℝ)).sub (hx1 hx b hb)).mul (hx2 hx b hb).exp
    have hSx : S x = 1 - ∫ u in b..x, hazard u * S u := hS x (by rwa [uIcc_of_le hbT] at hx)
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply]
    rw [hSx]
    ring
  obtain ⟨c, hc⟩ := hΦac.const_of_ae_hasDerivAt_zero hderiv
  have hcb : c = 1 := by
    have := hc b hb
    simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, intervalIntegral.integral_same,
      sub_zero, Real.exp_zero, mul_one] at this
    exact this.symm
  intro t ht
  have h := hc t (by rwa [uIcc_of_le hbT])
  simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, hcb] at h
  rw [hS t ht, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left h

/-- **Probability of infection under the hazard model.** Let `μ` be a probability measure, and
let `τ` be the time of a person's first infection and `D` the time at which they die or emigrate,
measurable and independent. Let the hazard `λ = hazard` be locally integrable, and let the
person be of age `a ≥ 0` at time `T`, born at `T - a`. Suppose that they are uninfected at birth
and are infected at rate `λ` while uninfected: for every `t ∈ [T - a, T]`,
`μ(τ ≤ t) = ∫ u in T - a..t, λ u * μ(τ > u)`, that is, `τ` puts no mass at or before `T - a`
and has the density `λ u * μ(τ > u)` on `(T - a, T]`, the density of a time with hazard `λ`
(`exists_infectionTime` builds such a time for every hazard `λ ≥ 0`). Suppose also that they are
alive at `T` with positive probability, `μ(D > T) ≠ 0`. Then, with `H(s, t) = ∫ v in s..t, λ v`:

* the uninfected state survives as a pure death process with rate `λ`:
  `μ(τ > t) = exp (-H(T - a, t))` for every `t ∈ [T - a, T]`;
* given that they are alive at `T`, the probability that they have been infected, and so,
  infection being lifelong, that they are infected at `T`, is
  `μ(τ ≤ T | D > T) = P(a, T) = probEverInfected λ a T`;
* for every year `[u, u + 1] ⊆ [T - a, T]`, the probability of infection during the year for
  someone uninfected at its start is `μ(τ ≤ u + 1 | τ > u) = 1 - exp (-H(u, u + 1))`, the annual
  risk of infection of `annual_risk`.

The model is that of R. M. G. J. Houben and P. J. Dodd, PLoS Medicine 13 (2016), e1002152,
Methods, and S1 Text, “Modelling LTBI burden given ARI”. -/
theorem prob_infected {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ D : Ω → ℝ} (hτ : Measurable τ) (hD : Measurable D) (hτD : τ ⟂ᵢ[μ] D)
    (hloc : LocallyIntegrable hazard) {a T : ℝ} (ha : 0 ≤ a)
    (hhaz : ∀ t ∈ Icc (T - a) T,
      μ.real {ω | τ ω ≤ t} = ∫ u in T - a..t, hazard u * μ.real {ω | u < τ ω})
    (halive : μ {ω | T < D ω} ≠ 0) :
    (∀ t ∈ Icc (T - a) T, μ.real {ω | t < τ ω} = Real.exp (-∫ u in T - a..t, hazard u)) ∧
      (μ[|{ω | T < D ω}]).real {ω | τ ω ≤ T} = probEverInfected hazard a T ∧
      ∀ u, T - a ≤ u → u + 1 ≤ T →
        (μ[|{ω | u < τ ω}]).real {ω | τ ω ≤ u + 1} =
          1 - Real.exp (-∫ v in u..u + 1, hazard v) := by
  set S : ℝ → ℝ := fun u => μ.real {ω | u < τ ω} with hSdef
  have hanti : Antitone S := fun u u' huu' =>
    measureReal_mono fun ω (hω : u' < τ ω) => (show u < τ ω from huu'.trans_lt hω)
  have hcompl : ∀ t, S t = 1 - μ.real {ω | τ ω ≤ t} := by
    intro t
    have hset : {ω | t < τ ω} = {ω | τ ω ≤ t}ᶜ := by
      ext ω
      simp
    simp only [hSdef, hset]
    exact probReal_compl_eq_one_sub (hτ measurableSet_Iic)
  have hHi := intervalIntegrable_of_locallyIntegrable hloc (T - a) T
  have hg : IntervalIntegrable (fun u => hazard u * S u) volume (T - a) T := by
    refine intervalIntegrable_iff.2 (Integrable.mul_bdd (intervalIntegrable_iff.1 hHi)
      hanti.measurable.aestronglyMeasurable (c := 1) (ae_of_all _ fun u => ?_))
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hsurv := eq_exp_of_volterra (S := S) (by linarith) hHi hg fun t ht => by
    rw [hcompl t, hhaz t ht]
  -- the probability of having been infected by `T`
  have hinf : μ.real {ω | τ ω ≤ T} = probEverInfected hazard a T := by
    have := hsurv T ⟨by linarith, le_rfl⟩
    rw [hcompl T] at this
    rw [probEverInfected, ← this]
    ring
  refine ⟨hsurv, ?_, fun u hu hu1 => ?_⟩
  · -- conditioning on survival to `T`, which is independent of the infection time
    have hmeasD : MeasurableSet {ω | T < D ω} := hD measurableSet_Ioi
    have hind : μ ({ω | T < D ω} ∩ {ω | τ ω ≤ T}) = μ {ω | T < D ω} * μ {ω | τ ω ≤ T} := by
      rw [inter_comm, mul_comm]
      exact hτD.measure_inter_preimage_eq_mul (Iic T) (Ioi T) measurableSet_Iic
        measurableSet_Ioi
    rw [measureReal_def, cond_apply hmeasD, hind, ← mul_assoc,
      ENNReal.inv_mul_cancel halive (measure_ne_top _ _), one_mul, ← measureReal_def, hinf]
  · -- the annual risk of infection among those still uninfected at `u`
    have hmeas : MeasurableSet {ω | u < τ ω} := hτ measurableSet_Ioi
    have hSu := hsurv u ⟨hu, by linarith⟩
    have hSu1 := hsurv (u + 1) ⟨by linarith, hu1⟩
    have hset : {ω | u < τ ω} ∩ {ω | τ ω ≤ u + 1} = {ω | u < τ ω} \ {ω | u + 1 < τ ω} := by
      ext ω
      simp
    have hsplit : ∫ v in T - a..u + 1, hazard v =
        (∫ v in T - a..u, hazard v) + ∫ v in u..u + 1, hazard v :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_locallyIntegrable hloc _ _)
        (intervalIntegrable_of_locallyIntegrable hloc _ _)).symm
    have hpos : μ {ω | u < τ ω} ≠ 0 := by
      intro h0
      have : S u = 0 := by simp [hSdef, measureReal_def, h0]
      rw [hSu] at this
      exact (Real.exp_pos _).ne' this
    rw [measureReal_def, cond_apply hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv, hset,
      ← measureReal_def, ← measureReal_def,
      measureReal_sdiff (s₁ := {ω | u < τ ω}) (s₂ := {ω | u + 1 < τ ω})
        (fun ω (hω : u + 1 < τ ω) => (show u < τ ω by linarith)) (hτ measurableSet_Ioi)
        (measure_ne_top _ _)]
    change (S u)⁻¹ * (S u - S (u + 1)) = _
    rw [hSu, hSu1, hsplit, neg_add, Real.exp_add]
    field_simp

-- `∫ u in b..t, λ u * exp (-H(b, u)) = 1 - exp (-H(b, t))`: the density of the first infection
-- time integrates to the infected fraction.
private theorem integral_hazard_mul_exp (hloc : LocallyIntegrable hazard) (b t : ℝ) :
    ∫ u in b..t, hazard u * Real.exp (-∫ v in b..u, hazard v) =
      1 - Real.exp (-∫ v in b..t, hazard v) := by
  have hHi := intervalIntegrable_of_locallyIntegrable hloc b t
  have hb : b ∈ uIcc b t := left_mem_uIcc
  have hHac := (hHi.absolutelyContinuousOnInterval_intervalIntegral hb).neg
  obtain ⟨C, hC⟩ := hHac.exists_bound
  obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-C) C) isCompact_Icc
  have hFac : AbsolutelyContinuousOnInterval
      (fun u => -Real.exp (-∫ v in b..u, hazard v)) b t :=
    (hK.comp_absolutelyContinuousOnInterval (fun x hx => abs_le.1 (hC x hx)) hHac).neg
  have h := hFac.integral_deriv_eq_sub
  have hderiv : ∀ᵐ x, x ∈ uIoc b t → hazard x * Real.exp (-∫ v in b..x, hazard v) =
      deriv (fun u => -Real.exp (-∫ v in b..u, hazard v)) x := by
    filter_upwards [hHi.ae_hasDerivAt_integral] with x hx hxI
    have h' : HasDerivAt (fun u => -Real.exp (-∫ v in b..u, hazard v))
        (-(Real.exp (-∫ v in b..x, hazard v) * -hazard x)) x :=
      (((hx (uIoc_subset_uIcc hxI) b hb).neg).exp).neg
    rw [h'.deriv]
    ring
  rw [intervalIntegral.integral_congr_ae hderiv, h, intervalIntegral.integral_same, neg_zero,
    Real.exp_zero]
  ring

-- For every hazard `λ ≥ 0` and `b ≤ T` there is an infection time with hazard `λ` on `[b, T]`,
-- no mass at or before `b`, as in `prob_infected`: the first time at which `H(b, ·)` reaches an
-- exponential variable `E` of mean `1`, or `T + 1` if `E > H(b, T)`.
theorem exists_infectionTime (hnonneg : ∀ u, 0 ≤ hazard u) (hloc : LocallyIntegrable hazard)
    {b T : ℝ} (hbT : b ≤ T) :
    ∃ τ : ℝ → ℝ, Measurable τ ∧ ∀ t ∈ Icc b T,
      (expMeasure 1).real {E | τ E ≤ t} =
        ∫ u in b..t, hazard u * (expMeasure 1).real {E | u < τ E} := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  set H : ℝ → ℝ := fun t => ∫ v in b..t, hazard v with hHdef
  have hHc : Continuous H :=
    intervalIntegral.continuous_primitive (intervalIntegrable_of_locallyIntegrable hloc) b
  have hHmono : Monotone H := by
    intro t t' htt'
    have h := intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_locallyIntegrable hloc b t')
      (intervalIntegrable_of_locallyIntegrable hloc b t)
    have h0 : 0 ≤ ∫ v in t..t', hazard v :=
      intervalIntegral.integral_nonneg htt' fun v _ => hnonneg v
    simp only [hHdef]
    linarith
  have hH0 : ∀ t, b ≤ t → 0 ≤ H t := fun t ht => by
    simpa [hHdef] using hHmono ht
  -- the first time at which the cumulative hazard reaches the exponential clock `E`
  let A : ℝ → Set ℝ := fun E => Icc b T ∩ {s | E ≤ H s}
  let τ : ℝ → ℝ := fun E => if E ≤ H T then sInf (A E) else T + 1
  have hAne : ∀ E, E ≤ H T → (A E).Nonempty := fun E hE => ⟨T, ⟨hbT, le_rfl⟩, hE⟩
  have hAbdd : ∀ E, BddBelow (A E) := fun E => ⟨b, fun s hs => hs.1.1⟩
  have hAclosed : ∀ E, IsClosed (A E) := fun E =>
    isClosed_Icc.inter (isClosed_le continuous_const hHc)
  have hτle : ∀ E, ∀ t ∈ Icc b T, τ E ≤ t ↔ E ≤ H t := by
    intro E t ht
    by_cases hE : E ≤ H T
    · have hmem := (hAclosed E).csInf_mem (hAne E hE) (hAbdd E)
      simp only [τ, hE, ↓reduceIte]
      constructor
      · intro hle
        exact hmem.2.trans (hHmono hle)
      · intro hEt
        exact csInf_le (hAbdd E) ⟨ht, hEt⟩
    · simp only [τ, hE, ↓reduceIte]
      replace hE := not_le.1 hE
      constructor
      · intro hle
        linarith [ht.2]
      · intro hEt
        linarith [hHmono ht.2]
  have hτmono : Monotone τ := by
    intro E E' hEE'
    by_cases hE' : E' ≤ H T
    · have hE : E ≤ H T := hEE'.trans hE'
      simp only [τ, hE, hE', ↓reduceIte]
      exact csInf_le_csInf (hAbdd E) (hAne E' hE') fun s hs => ⟨hs.1, hEE'.trans hs.2⟩
    · simp only [τ, hE', ↓reduceIte]
      split_ifs with hE
      · exact (csInf_le (hAbdd E) ⟨⟨hbT, le_rfl⟩, hE⟩).trans (by linarith)
      · exact le_rfl
  have hcdf : ∀ t ∈ Icc b T, (expMeasure 1).real {E | τ E ≤ t} = 1 - Real.exp (-H t) := by
    intro t ht
    have hset : {E | τ E ≤ t} = Iic (H t) := by
      ext E
      exact hτle E t ht
    rw [hset, ← cdf_eq_real, cdf_expMeasure_eq one_pos]
    simp [hH0 t ht.1]
  have hsurv : ∀ u ∈ Icc b T, (expMeasure 1).real {E | u < τ E} = Real.exp (-H u) := by
    intro u hu
    have hset : {E | u < τ E} = {E | τ E ≤ u}ᶜ := by
      ext E
      simp
    rw [hset, probReal_compl_eq_one_sub (measurableSet_le hτmono.measurable measurable_const),
      hcdf u hu]
    ring
  refine ⟨τ, hτmono.measurable, fun t ht => ?_⟩
  rw [hcdf t ht, ← integral_hazard_mul_exp hloc b t]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le ht.1] at hu
  simp only [hsurv u ⟨hu.1, hu.2.trans ht.2⟩, hHdef]

end Domains.Biology.Epidemiology.CumulativeHazardPrevalence
