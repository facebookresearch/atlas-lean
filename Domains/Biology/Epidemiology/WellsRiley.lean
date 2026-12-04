/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic

import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import MathlibExt.Probability.Distributions.PoissonGamma
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Wells–Riley equation

A well-mixed room of volume `V` is ventilated with outdoor air, which carries no infectious
quanta, at the rate `Q`. It holds `I` infectors, each emitting quanta at the rate `q`, so the
quanta concentration `C` obeys the mass balance `V * C' = I * q - Q * C`. Susceptibles breathe at
the pulmonary ventilation rate `p` for an exposure time `t`; the number of quanta a susceptible
inhales is Poisson with mean equal to the inhaled dose `∫ τ in 0..t, p * C τ`, and a susceptible
is infected when it inhales at least one quantum. All rates are in one consistent unit of time.

## Main result

* `wells_riley_equation`: for `V, Q, q, p, t > 0` and a natural number `I`,
  - a constant concentration solves the mass balance exactly when it is `I * q / Q`, the steady
    state, and every solution on `τ ≥ 0` is
    `C τ = I * q / Q + (C 0 - I * q / Q) * exp (-(τ / (V / Q)))`, so it tends to `I * q / Q` on
    the time scale `V / Q`;
  - for a solution that starts at the steady state the dose `∫ τ in 0..t, p * C τ` is
    `I * q * p * t / Q`; under any law on `ℕ^S` of the numbers of quanta that `S` susceptibles
    inhale whose marginals are Poisson with that mean, each number has mean `I * q * p * t / Q`
    and is at least one with probability `P = 1 - exp (-(I * q * p * t / Q))`, and the expected
    number of susceptibles who inhale at least one quantum is `S * P`, by linearity of
    expectation, with no independence assumed;
  - a Poisson number with mean one is at least one with probability `1 - exp (-1)`, so in this
    model a dose of one quantum infects with probability `1 - exp (-1)`;
  - for a target `P*` with `0 < P* < 1`, `P ≤ P*` if and only if
    `Q ≥ I * q * p * t / (-log (1 - P*))`.

## Modelling notes

The volume `V` enters only the transient: the steady state `I * q / Q` and everything computed
from it do not depend on it. The balance is that of `Engineering.VentilationBalance` with zero
outdoor concentration and source `I * q`; the proofs use the compartment `amount` of
`MathlibExt.Analysis.ODE.ConstantInputRelaxation`, whose uniqueness theorem identifies every
solution with it. Removal by deposition, inactivation or filtration at a first-order rate `k`
turns the balance into `V * C' = I * q - (Q + k * V) * C`, so it enters as the equivalent
ventilation `k * V` added to `Q`. The steady-state formulas describe an exposure in a room at its
steady state; a room that starts at another concentration approaches it on the time scale
`V / Q`.

## References

* E. C. Riley, G. Murphy, R. L. Riley, *Airborne spread of measles in a suburban elementary
  school*, American Journal of Epidemiology 107 (1978), 421–432,
  https://doi.org/10.1093/oxfordjournals.aje.a112560: the original form of the equation, for the
  number of new cases among the susceptibles.
* H. Dai, B. Zhao, *Association of the infection probability of COVID-19 with ventilation rates
  in confined spaces*, Building Simulation 13 (2020), 1321–1327,
  https://doi.org/10.1007/s12273-020-0703-5, abstract: the infection probability given by the
  equation, with a quantum generation rate fitted to a reproduction number, and the ventilation
  rates that keep it below 1%.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open MathlibExt.Biology.Biophysics.CompartmentKinetics

namespace Domains.Biology.Epidemiology.WellsRiley

-- The mass balance `V * C' = E - Q * C`, divided by `V`, is the compartment equation with removal
-- rate `Q / V` and input rate `E / V`.
private theorem isSolution {V Q E : ℝ} {C : ℝ → ℝ}
    (hC : ∀ τ, 0 ≤ τ → HasDerivAt C ((E - Q * C τ) / V) τ) :
    IsSolution (Q / V) (E / V) C := by
  intro τ hτ
  convert hC τ hτ using 1
  ring

-- The steady amount of that compartment equation is `E / Q`.
private theorem steadyAmount_eq {V Q E : ℝ} (hV : 0 < V) (hQ : 0 < Q) :
    steadyAmount (Q / V) (E / V) = E / Q := by
  rw [steadyAmount]
  field_simp

-- Every solution relaxes to `E / Q` on the time scale `V / Q`.
private theorem concentration_eq {V Q E : ℝ} (hV : 0 < V) (hQ : 0 < Q) {C : ℝ → ℝ}
    (hC : ∀ τ, 0 ≤ τ → HasDerivAt C ((E - Q * C τ) / V) τ) {τ : ℝ} (hτ : 0 ≤ τ) :
    C τ = E / Q + (C 0 - E / Q) * Real.exp (-(τ / (V / Q))) := by
  rw [(isSolution hC).eq_amount hτ, amount_eq_of_ne_zero (div_ne_zero hQ.ne' hV.ne'),
    ← steadyAmount, steadyAmount_eq hV hQ]
  congr 3
  field_simp

-- Every solution tends to `E / Q`.
private theorem tendsto_concentration {V Q E : ℝ} (hV : 0 < V) (hQ : 0 < Q) {C : ℝ → ℝ}
    (hC : ∀ τ, 0 ≤ τ → HasDerivAt C ((E - Q * C τ) / V) τ) :
    Tendsto C atTop (𝓝 (E / Q)) := by
  have h := tendsto_amount (div_pos hQ hV) (E / V) (C 0)
  rw [steadyAmount_eq hV hQ] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with τ hτ
  exact ((isSolution hC).eq_amount hτ).symm

-- A Poisson count with mean `r` is at least one with probability `1 - exp (-r)`.
private theorem measureReal_one_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : Ω → ℕ}
    {r : NNReal} (hN : HasLaw N (poissonMeasure r) μ) :
    μ.real {ω | 1 ≤ N ω} = 1 - Real.exp (-(r : ℝ)) := by
  rw [hN.measureReal_eq (p := fun n => 1 ≤ n) MeasurableSet.of_discrete]
  have h := poissonMeasure_real_Ici_succ r 0
  rw [zero_add, poissonCDF_zero_right] at h
  exact h

-- `1 - exp (-(x / Q)) ≤ P` exactly when `Q ≥ x / (-log (1 - P))`, for `Q > 0` and `0 < P < 1`.
private theorem ventilation_iff {x Q P : ℝ} (hQ : 0 < Q) (hP0 : 0 < P) (hP1 : P < 1) :
    1 - Real.exp (-(x / Q)) ≤ P ↔ x / -Real.log (1 - P) ≤ Q := by
  have hL : 0 < -Real.log (1 - P) := neg_pos.2 (Real.log_neg (by linarith) (by linarith))
  have h : 1 - Real.exp (-(x / Q)) ≤ P ↔ 1 - P ≤ Real.exp (-(x / Q)) := by
    constructor <;> intro h <;> linarith
  rw [h, ← Real.log_le_iff_le_exp (by linarith), le_neg, div_le_iff₀ hQ, div_le_iff₀ hL,
    mul_comm]

/-- **Wells–Riley equation with room mass balance.** Consider a well-mixed room of volume $V > 0$,
ventilated at the rate $Q > 0$ with outdoor air, which carries no quanta, holding $I \ge 0$
infectors ($I$ a natural number) who each emit infectious quanta at the rate $q > 0$, and
susceptibles who breathe at the pulmonary ventilation rate $p > 0$ for an exposure time $t > 0$, all
rates in one unit of time. The quanta concentration $C$ obeys the mass balance
$V\,C'(\tau) = Iq - Q\,C(\tau)$ for $\tau \ge 0$, with a two-sided derivative at every such
$\tau$.

1. A constant concentration $c$ solves the mass balance if and only if $c = Iq/Q$: the steady
   state is $Iq/Q$. Every solution satisfies
   $C(\tau) = Iq/Q + (C(0) - Iq/Q)\,e^{-\tau/(V/Q)}$ for $\tau \ge 0$, so it tends to $Iq/Q$
   as $\tau \to \infty$, on the time scale $V/Q$.
2. If a solution starts at the steady state, $C(0) = Iq/Q$, the dose inhaled over the exposure is
   $\int_0^t p\,C(\tau)\,d\tau = Iqpt/Q$. Let $\nu$ be a probability law on $\mathbb{N}^S$ of
   the numbers $(N_1, \dots, N_S)$ of quanta that $S$ susceptibles inhale, under which each $N_i$
   is Poisson with mean equal to that dose. Then each $N_i$ has mean $Iqpt/Q$ and is at least one
   with probability $P = 1 - \exp(-Iqpt/Q)$, and the expected number of $i$ with $N_i \ge 1$ is
   $SP$: reading infection as inhaling at least one quantum, $P$ is the infection probability and
   $SP$ the expected number of new cases. The law $\nu$ need not make the $N_i$ independent.
3. A Poisson number of quanta with mean one is at least one with probability $1 - e^{-1}$, so in
   this model a dose of one quantum infects with probability $1 - e^{-1}$, as the definition of a
   quantum requires.
4. For every target $P^\ast$ with $0 < P^\ast < 1$, $P \le P^\ast$ holds if and only if
   $Q \ge Iqpt/(-\ln(1 - P^\ast))$.

E. C. Riley, G. Murphy and R. L. Riley, *Airborne spread of measles in a suburban elementary
school*, American Journal of Epidemiology 107 (1978), 421–432, give the original form of the
equation, for the number of new cases. H. Dai and B. Zhao, *Association of the infection
probability of COVID-19 with ventilation rates in confined spaces*, Building Simulation 13
(2020), 1321–1327, in their abstract, use the equation with a quantum generation rate fitted to a
reproduction number to find the ventilation rates that keep the infection probability below 1%. -/
theorem wells_riley_equation {V Q q p t : ℝ} (I : ℕ) (hV : 0 < V) (hQ : 0 < Q) (hq : 0 < q)
    (hp : 0 < p) (ht : 0 < t) :
    (∀ c : ℝ, (∀ τ, 0 ≤ τ → HasDerivAt (fun _ : ℝ => c) ((I * q - Q * c) / V) τ) ↔
      c = I * q / Q) ∧
    (∀ C : ℝ → ℝ, (∀ τ, 0 ≤ τ → HasDerivAt C ((I * q - Q * C τ) / V) τ) →
      (∀ τ, 0 ≤ τ → C τ = I * q / Q + (C 0 - I * q / Q) * Real.exp (-(τ / (V / Q)))) ∧
      Tendsto C atTop (𝓝 (I * q / Q)) ∧
      (C 0 = I * q / Q →
        ∫ τ in (0 : ℝ)..t, p * C τ = I * q * p * t / Q ∧
        ∀ {S : ℕ} (ν : Measure (Fin S → ℕ)) [IsProbabilityMeasure ν],
          (∀ i, HasLaw (fun N => N i) (poissonMeasure (∫ τ in (0 : ℝ)..t, p * C τ).toNNReal) ν) →
          (∀ i, ∫ N, (N i : ℝ) ∂ν = I * q * p * t / Q) ∧
          (∀ i, ν.real {N | 1 ≤ N i} = 1 - Real.exp (-(I * q * p * t / Q))) ∧
          ∫ N, (#{i | 1 ≤ N i} : ℝ) ∂ν = S * (1 - Real.exp (-(I * q * p * t / Q))))) ∧
    (poissonMeasure 1).real {n | 1 ≤ n} = 1 - Real.exp (-1) ∧
    ∀ Pstar : ℝ, 0 < Pstar → Pstar < 1 →
      (1 - Real.exp (-(I * q * p * t / Q)) ≤ Pstar ↔
        I * q * p * t / -Real.log (1 - Pstar) ≤ Q) := by
  refine ⟨fun c => ⟨fun hc => ?_, fun hc τ _ => ?_⟩, fun C hC => ?_,
    by simpa using measureReal_one_le (HasLaw.id (μ := poissonMeasure 1)),
    fun Pstar h0 h1 => ventilation_iff hQ h0 h1⟩
  · -- A constant has derivative zero, so `I * q - Q * c = 0`.
    have h := (hc 0 le_rfl).unique (hasDerivAt_const 0 c)
    rw [div_eq_zero_iff, sub_eq_zero] at h
    rw [eq_div_iff hQ.ne']
    rcases h with h | h
    · linarith
    · exact absurd h hV.ne'
  · have h : ((I : ℝ) * q - Q * c) / V = 0 := by
      rw [hc]
      field_simp
      ring
    rw [h]
    exact hasDerivAt_const τ c
  have hsteady : C 0 = I * q / Q → ∀ τ, 0 ≤ τ → C τ = I * q / Q := by
    intro h0 τ hτ
    rw [concentration_eq hV hQ hC hτ, h0, sub_self, zero_mul, add_zero]
  refine ⟨fun τ hτ => concentration_eq hV hQ hC hτ, tendsto_concentration hV hQ hC,
    fun h0 => ?_⟩
  -- At the steady state the dose is `I * q * p * t / Q`.
  have hdose : ∫ τ in (0 : ℝ)..t, p * C τ = I * q * p * t / Q := by
    have hcongr : ∀ τ ∈ Set.uIcc 0 t, p * C τ = p * (I * q / Q) := by
      intro τ hτ
      rw [Set.uIcc_of_le ht.le] at hτ
      rw [hsteady h0 τ hτ.1]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨hdose, fun {S} ν _ hN => ?_⟩
  have hD : ((∫ τ in (0 : ℝ)..t, p * C τ).toNNReal : ℝ) = I * q * p * t / Q := by
    rw [hdose]
    exact Real.coe_toNNReal _ (by positivity)
  set r := (∫ τ in (0 : ℝ)..t, p * C τ).toNNReal
  -- The indicator of `{n | 1 ≤ n}`, which counts a susceptible who inhales a quantum.
  set g : ℕ → ℝ := (Set.Ici 1).indicator 1 with hg
  have hgint : Integrable g (poissonMeasure r) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hone : ∀ i, ∫ N, g (N i) ∂ν = 1 - Real.exp (-(r : ℝ)) := by
    intro i
    have h := (hN i).integral_comp (f := g) hgint.aestronglyMeasurable
    rw [Function.comp_def] at h
    rw [h, integral_indicator_one measurableSet_Ici]
    have h1 := poissonMeasure_real_Ici_succ r 0
    rwa [zero_add, poissonCDF_zero_right] at h1
  have hcard : ∀ N : Fin S → ℕ, (#{i | 1 ≤ N i} : ℝ) = ∑ i, g (N i) := by
    intro N
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hg, Set.indicator, Set.mem_Ici]
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · have h := (hN i).integral_comp (f := fun n : ℕ => (n : ℝ))
      Measurable.of_discrete.aestronglyMeasurable
    rw [Function.comp_def, integral_natCast_poissonMeasure, hD] at h
    exact h
  · rw [measureReal_one_le (hN i), hD]
  · simp_rw [hcard]
    rw [integral_finsetSum (f := fun i (N : Fin S → ℕ) => g (N i)) _
      fun i _ => (hN i).integrable_comp hgint]
    rw [Finset.sum_congr rfl fun i _ => hone i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hD]

end Domains.Biology.Epidemiology.WellsRiley
