/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# SIRD model with time-distributed recovery and death rates

In a closed population of size `N`, let `S`, `I`, `R`, `D` be the numbers of susceptible,
infected, recovered and dead individuals, and `J(t) = β(t) S(t) I(t) / N` the incidence. The
recovery and death rates `r(s)` and `d(s)` depend on the time `s` since infection: of the
individuals infected at time `η`, a fraction `r(t - η) dt` recovers and a fraction `d(t - η) dt`
dies during `[t, t + dt]`, so that `∫₀ˢ (r + d)` is the fraction of an infection cohort that has
recovered or died by time `s` after infection. The model of Ghosh, Volpert and Banerjee (2022)
is

  `S' = -J`,   `I' = J - ∫₀ᵗ (r(t - η) + d(t - η)) J(η) dη`,
  `R' = ∫₀ᵗ r(t - η) J(η) dη`,   `D' = ∫₀ᵗ d(t - η) J(η) dη`,

with no incidence before time `0`, `I(0) = I₀ > 0` and `R(0) = D(0) = 0`; the source takes
`S(0) = N`, and here `S(0) = N - I₀` (see Conventions).

## Main definition

* `IsSolution N I₀ β r d S I R D`: `(S, I, R, D)` solves the model for `t > 0`, is continuous
  from the right at `0` with the initial values above, and the kernels satisfy `r, d ≥ 0`, are
  integrable on `[0, ∞)` and have `∫₀^∞ (r + d) ≤ 1`.

## Main results

* `IsSolution.positivity`: for a transmission rate `β ≥ 0` continuous on `[0, ∞)` and `I₀ ≤ N`,
  `S(t), R(t), D(t) ≥ 0` and `I(t) > 0` for every `t ≥ 0`; in fact `I(t) ≥ I₀`
  (`IsSolution.initial_le_infected`), and `S(t) = S(0) exp(-∫₀ᵗ β I / N)`
  (`IsSolution.susceptible_eq_mul_exp`).
* `IsSolution.hasDerivAt_of_stepKernel`: if `r = r₀` and `d = d₀` on `[0, τ)` and both vanish
  from the disease duration `τ > 0` on, then for `t ≥ τ` the model reads
  `I' = J - (r₀ + d₀) ∫_{t-τ}^t J`, `R' = r₀ ∫_{t-τ}^t J` and `D' = d₀ ∫_{t-τ}^t J`.
* `IsSolution.transmissionRate_eq`: for `β` continuous on `[0, ∞)`, the transmission rate is
  read off incidence, prevalence, cumulative incidence and `S(0)`,
  `β(t) = N J(t) / (I(t) (S(0) - ∫₀ᵗ J))`, at every `t ≥ 0` with `I(t) ≠ 0` and `S(t) ≠ 0`, and
  so at every `t ≥ 0` when moreover `β ≥ 0` and `I₀ < N` (`IsSolution.transmissionRate_eq_of_lt`).
  It rests on `S(t) = S(0) - ∫₀ᵗ J` (`IsSolution.susceptible_eq_sub_integral`).
* `IsSolution.total_eq`: for `β` continuous on `[0, ∞)`, `S + I + R + D = N` on `[0, ∞)`, and so
  `I(t) = I₀ + ∫₀ᵗ J - R(t) - D(t)` (`IsSolution.infected_eq`), the source's (1) with the initial
  cases.

## Conventions

* The equations are asked for `t > 0`, and the compartments to be continuous from the right at
  `t = 0`. The source's convention `J(t) = 0` for `t ≤ 0` concerns the history before time `0`:
  the integrals start at `0`, and no equation is asked at `t = 0`, where only the initial values
  and the continuity from the right are.
* Lean reads the integral of a non-integrable function as `0`, so the kernels are asked to be
  integrable on `[0, ∞)`, and the results that integrate the equations ask `β` to be continuous
  on `[0, ∞)`, so that `J` is.
* The source sets `S(0) = N` with `I(0) = I₀`, an initial population of `N + I₀`; with
  `S(0) = N - I₀` it is `N`, and it stays `N` (`IsSolution.total_eq`).

## References

* S. Ghosh, V. Volpert, M. Banerjee, *An epidemic model with time-distributed recovery and death
  rates*, Bull. Math. Biol. 84 (2022), 78, doi:10.1007/s11538-022-01028-0: Section 2.1, model
  (2a)–(2d); Section 2.2, positiveness of solutions; Section 2.3, (5)–(6); Section 6, Theorem 1,
  (12).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Domains.Biology.Epidemiology.DistributedRecoverySIRD

/-- **SIRD model with time-distributed recovery and death rates** (Ghosh, Volpert and Banerjee
2022). In a closed population of size `N > 0`, `IsSolution N I₀ β r d S I R D` states that the
numbers `S`, `I`, `R`, `D` of susceptible, infected, recovered and dead individuals solve, at
every time `t > 0`, with the incidence `J(t) = β(t) S(t) I(t) / N`,

`S'(t) = -J(t)`,   `I'(t) = J(t) - ∫₀ᵗ (r(t - η) + d(t - η)) J(η) dη`,
`R'(t) = ∫₀ᵗ r(t - η) J(η) dη`,   `D'(t) = ∫₀ᵗ d(t - η) J(η) dη`,

and are continuous from the right at `0`, with `S(0) = N - I₀`, `I(0) = I₀ > 0` and
`R(0) = D(0) = 0`. Here `β` is the transmission rate, and `r(s), d(s) ≥ 0` are the recovery and
death rates at time `s ≥ 0` since infection, integrable on `[0, ∞)` with
`∫₀^∞ (r(s) + d(s)) ds ≤ 1`. The integrals start at `0` because there is no incidence before
time `0`.

Source: S. Ghosh, V. Volpert, M. Banerjee, *An epidemic model with time-distributed recovery and
death rates*, Bull. Math. Biol. 84 (2022), 78, Section 2.1, model (2a)–(2d), with `S(0) = N - I₀`
in place of the source's `S(0) = N`. -/
structure IsSolution (N I₀ : ℝ) (β r d S I R D : ℝ → ℝ) : Prop where
  /-- The population size is positive. -/
  population_pos : 0 < N
  /-- The initial number of infected individuals is positive. -/
  initial_pos : 0 < I₀
  /-- The recovery rate is nonnegative at every time since infection. -/
  recovery_nonneg : ∀ s, 0 ≤ s → 0 ≤ r s
  /-- The death rate is nonnegative at every time since infection. -/
  death_nonneg : ∀ s, 0 ≤ s → 0 ≤ d s
  /-- The recovery rate is integrable on `[0, ∞)`. -/
  integrableOn_recovery : IntegrableOn r (Ici 0)
  /-- The death rate is integrable on `[0, ∞)`. -/
  integrableOn_death : IntegrableOn d (Ici 0)
  /-- At most the whole of an infection cohort recovers or dies: `∫₀^∞ (r + d) ≤ 1`. -/
  integral_le_one : ∫ s in Ici 0, (r s + d s) ≤ 1
  /-- Susceptibles are infected at the incidence `J = β S I / N`. -/
  hasDerivAt_susceptible : ∀ t, 0 < t → HasDerivAt S (-(β t * S t * I t / N)) t
  /-- Infected individuals arrive at the incidence and leave by recovery or death. -/
  hasDerivAt_infected : ∀ t, 0 < t → HasDerivAt I
    (β t * S t * I t / N - ∫ η in 0..t, (r (t - η) + d (t - η)) * (β η * S η * I η / N)) t
  /-- Recoveries at time `t` come from the cohorts infected at the times `η ≤ t`. -/
  hasDerivAt_recovered : ∀ t, 0 < t →
    HasDerivAt R (∫ η in 0..t, r (t - η) * (β η * S η * I η / N)) t
  /-- Deaths at time `t` come from the cohorts infected at the times `η ≤ t`. -/
  hasDerivAt_dead : ∀ t, 0 < t →
    HasDerivAt D (∫ η in 0..t, d (t - η) * (β η * S η * I η / N)) t
  /-- The susceptibles are continuous from the right at `0`. -/
  continuousWithinAt_susceptible : ContinuousWithinAt S (Ici 0) 0
  /-- The infected individuals are continuous from the right at `0`. -/
  continuousWithinAt_infected : ContinuousWithinAt I (Ici 0) 0
  /-- The recovered individuals are continuous from the right at `0`. -/
  continuousWithinAt_recovered : ContinuousWithinAt R (Ici 0) 0
  /-- The dead are continuous from the right at `0`. -/
  continuousWithinAt_dead : ContinuousWithinAt D (Ici 0) 0
  /-- Initially `N - I₀` individuals are susceptible. -/
  susceptible_zero : S 0 = N - I₀
  /-- Initially `I₀` individuals are infected. -/
  infected_zero : I 0 = I₀
  /-- Initially nobody has recovered. -/
  recovered_zero : R 0 = 0
  /-- Initially nobody has died. -/
  dead_zero : D 0 = 0

-- For a kernel `k ≥ 0` integrable on `(0, ∞)` and `f ≥ 0` continuous on `[0, T]`, the outflow
-- `s ↦ ∫₀ˢ k(s - η) f(η) dη` is integrable on `[0, T]`, with integral at most
-- `(∫₀^∞ k) ∫₀ᵀ f`: on `(0, T]` it is the forward convolution of `f` (cut off after `T`) with `k`
-- (Mathlib's `posConvolution`), whose integral over `(0, ∞)` is the product of the integrals.
private lemma outflow_bound {k f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hk0 : ∀ s, 0 ≤ s → 0 ≤ k s)
    (hk : IntegrableOn k (Ioi 0)) (hf : ContinuousOn f (Icc 0 T))
    (hf0 : ∀ s ∈ Icc 0 T, 0 ≤ f s) :
    IntervalIntegrable (fun s => ∫ η in 0..s, k (s - η) * f η) volume 0 T ∧
      ∫ s in 0..T, ∫ η in 0..s, k (s - η) * f η ≤ (∫ x in Ioi 0, k x) * ∫ s in 0..T, f s := by
  set F : ℝ → ℝ := (Icc 0 T).indicator f with hF
  have hFi : IntegrableOn F (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Icc).2 hf.integrableOn_Icc).integrableOn
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x
    by_cases hx : x ∈ Icc 0 T
    · rw [hF, indicator_of_mem hx]
      exact hf0 x hx
    · rw [hF, indicator_of_notMem hx]
  set L := ContinuousLinearMap.mul ℝ ℝ
  have hL : ∀ a b : ℝ, L a b = a * b := fun a b => rfl
  have hpc : Integrable (posConvolution F k L volume) := integrable_posConvolution hFi hk L
  -- On `(0, ∞)` the forward convolution is its defining integral.
  have hpos : ∀ x ∈ Ioi (0 : ℝ),
      posConvolution F k L volume x = ∫ t in 0..x, L (F t) (k (x - t)) := by
    intro x hx
    rw [posConvolution, indicator_of_mem hx]
  -- On `(0, T]` the defining integral is the outflow.
  have hout : ∀ x ∈ Ioc (0 : ℝ) T,
      ∫ t in 0..x, L (F t) (k (x - t)) = ∫ η in 0..x, k (x - η) * f η := by
    intro x hx
    apply intervalIntegral.integral_congr
    intro η hη
    rw [uIcc_of_le hx.1.le] at hη
    simp only [hL]
    rw [hF, indicator_of_mem (show η ∈ Icc 0 T from ⟨hη.1, hη.2.trans hx.2⟩), mul_comm]
  have hint : IntegrableOn (fun x => ∫ t in 0..x, L (F t) (k (x - t))) (Ioi 0) :=
    hpc.integrableOn.congr_fun hpos measurableSet_Ioi
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ ∫ t in 0..x, L (F t) (k (x - t)) := by
    intro x hx
    refine intervalIntegral.integral_nonneg (le_of_lt hx) fun t ht => ?_
    rw [hL]
    exact mul_nonneg (hF0 t) (hk0 _ (sub_nonneg.2 ht.2))
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (hint.mono_set Ioc_subset_Ioi_self).congr_fun hout measurableSet_Ioc
  · have hinter : Ioi (0 : ℝ) ∩ Icc 0 T = Ioc 0 T := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨h0, -, hxT⟩
        exact ⟨h0, hxT⟩
      · rintro ⟨h0, hxT⟩
        exact ⟨h0, h0.le, hxT⟩
    calc ∫ s in 0..T, ∫ η in 0..s, k (s - η) * f η
        = ∫ s in Ioc 0 T, ∫ t in 0..s, L (F t) (k (s - t)) := by
          rw [intervalIntegral.integral_of_le hT]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs => (hout s hs).symm
      _ ≤ ∫ s in Ioi 0, ∫ t in 0..s, L (F t) (k (s - t)) :=
          setIntegral_mono_set hint ((ae_restrict_mem measurableSet_Ioi).mono hnonneg)
            (Eventually.of_forall Ioc_subset_Ioi_self)
      _ = L (∫ x in Ioi 0, F x) (∫ x in Ioi 0, k x) := integral_posConvolution hFi hk L
      _ = (∫ x in Ioi 0, k x) * ∫ s in 0..T, f s := by
          rw [hL, mul_comm, hF, setIntegral_indicator measurableSet_Icc, hinter,
            intervalIntegral.integral_of_le hT]

-- A kernel `g` equal to `c` on `[0, τ)` and to `0` from `τ` on only reads the last `τ` time
-- units: for `t ≥ τ ≥ 0`, `∫₀ᵗ g(t - η) f(η) dη = c ∫_{t-τ}^t f`.
private lemma integral_stepKernel_mul {g f : ℝ → ℝ} {c τ t : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t)
    (hg : ∀ s, 0 ≤ s → s < τ → g s = c) (hg' : ∀ s, τ ≤ s → g s = 0) :
    ∫ η in 0..t, g (t - η) * f η = c * ∫ η in (t - τ)..t, f η := by
  have ht : 0 ≤ t := hτ.trans hτt
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le (by linarith),
    ← integral_const_mul]
  calc ∫ η in Ioc 0 t, g (t - η) * f η
      = ∫ η in Ioc 0 t, (Ioc (t - τ) t).indicator (fun η => c * f η) η := by
        refine setIntegral_congr_fun measurableSet_Ioc fun η hη => ?_
        by_cases hη' : η ∈ Ioc (t - τ) t
        · rw [indicator_of_mem hη', hg (t - η) (by linarith [hη.2]) (by linarith [hη'.1])]
        · rw [indicator_of_notMem hη']
          have hτη : τ ≤ t - η := by
            by_contra hlt
            exact hη' ⟨by linarith, hη.2⟩
          rw [hg' _ hτη, zero_mul]
    _ = ∫ η in Ioc 0 t ∩ Ioc (t - τ) t, c * f η := setIntegral_indicator measurableSet_Ioc
    _ = ∫ η in Ioc (t - τ) t, c * f η := by
        rw [inter_eq_right.2 (Ioc_subset_Ioc_left (by linarith))]

-- A function continuous on `[0, t]` with derivative `0` on `(0, t)` takes the same value at `t`
-- as at `0`.
private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) (hf' : ∀ x ∈ Ioo 0 t, HasDerivAt f 0 x) : f t = f 0 := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => 0) ht hf hf'
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at this
  linarith

-- A function continuous from the right at `0` and differentiable on `(0, ∞)` is continuous on
-- `[0, ∞)`.
private lemma continuousOn_Ici_of_hasDerivAt {f f' : ℝ → ℝ} (h0 : ContinuousWithinAt f (Ici 0) 0)
    (hf : ∀ t, 0 < t → HasDerivAt f (f' t) t) : ContinuousOn f (Ici 0) := by
  intro t ht
  rcases (mem_Ici.1 ht).eq_or_lt with h | h
  · rw [← h]
    exact h0
  · exact (hf t h).continuousAt.continuousWithinAt

namespace IsSolution

variable {N I₀ : ℝ} {β r d S I R D : ℝ → ℝ}

-- The compartments are continuous on `[0, ∞)`.
private lemma continuousOn_susceptible (h : IsSolution N I₀ β r d S I R D) :
    ContinuousOn S (Ici 0) :=
  continuousOn_Ici_of_hasDerivAt h.continuousWithinAt_susceptible h.hasDerivAt_susceptible

private lemma continuousOn_infected (h : IsSolution N I₀ β r d S I R D) :
    ContinuousOn I (Ici 0) :=
  continuousOn_Ici_of_hasDerivAt h.continuousWithinAt_infected h.hasDerivAt_infected

private lemma continuousOn_recovered (h : IsSolution N I₀ β r d S I R D) :
    ContinuousOn R (Ici 0) :=
  continuousOn_Ici_of_hasDerivAt h.continuousWithinAt_recovered h.hasDerivAt_recovered

private lemma continuousOn_dead (h : IsSolution N I₀ β r d S I R D) :
    ContinuousOn D (Ici 0) :=
  continuousOn_Ici_of_hasDerivAt h.continuousWithinAt_dead h.hasDerivAt_dead

-- With a transmission rate continuous on `[0, ∞)`, the incidence is continuous there.
private lemma continuousOn_incidence (h : IsSolution N I₀ β r d S I R D)
    (hβ : ContinuousOn β (Ici 0)) : ContinuousOn (fun t => β t * S t * I t / N) (Ici 0) :=
  ((hβ.mul h.continuousOn_susceptible).mul h.continuousOn_infected).div_const N

-- **Susceptibles.** For `β` continuous on `[0, ∞)` and every `t ≥ 0`,
-- `S(t) = S(0) exp(-∫₀ᵗ β I / N)`: `S(t) exp(∫₀ᵗ β I / N)` has derivative `0` on `(0, ∞)`.
theorem susceptible_eq_mul_exp (h : IsSolution N I₀ β r d S I R D) (hβ : ContinuousOn β (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : S t = S 0 * Real.exp (-∫ s in 0..t, β s * I s / N) := by
  have hk : ContinuousOn (fun s => β s * I s / N) (Ici 0) :=
    (hβ.mul h.continuousOn_infected).div_const N
  -- The derivative of `K(x) = ∫₀ˣ β I / N` at `x > 0` is `β(x) I(x) / N`.
  have hK : ∀ x, 0 < x → HasDerivAt (fun u => ∫ s in 0..u, β s * I s / N) (β x * I x / N) x := by
    intro x hx
    exact intervalIntegral.integral_hasDerivAt_right
      ((hk.mono (by rw [uIcc_of_le hx.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((hk.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
      (hk.continuousAt (Ici_mem_nhds hx))
  have hKc : ContinuousOn (fun u => ∫ s in 0..u, β s * I s / N) (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (a := 0) (b := t) (f := fun s => β s * I s / N)
      ((hk.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).integrableOn_compact
        isCompact_uIcc)
    rwa [uIcc_of_le ht] at this
  have hconst := eq_of_hasDerivAt_zero
    (f := fun u => S u * Real.exp (∫ s in 0..u, β s * I s / N)) ht
    ((h.continuousOn_susceptible.mono Icc_subset_Ici_self).mul
      (Real.continuous_exp.comp_continuousOn hKc))
    (fun x hx => by
      convert (h.hasDerivAt_susceptible x hx.1).mul (hK x hx.1).exp using 1
      ring)
  simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one] at hconst
  rw [← hconst, Real.exp_neg, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

-- **Conservation of susceptibles and new infections.** For `β` continuous on `[0, ∞)` and
-- every `t ≥ 0`, `S(t) = S(0) - ∫₀ᵗ J`.
theorem susceptible_eq_sub_integral (h : IsSolution N I₀ β r d S I R D)
    (hβ : ContinuousOn β (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    S t = S 0 - ∫ η in 0..t, β η * S η * I η / N := by
  have hJ : IntervalIntegrable (fun η => β η * S η * I η / N) volume 0 t :=
    ((h.continuousOn_incidence hβ).mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
      ).intervalIntegrable
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun η => -(β η * S η * I η / N)) ht
    (h.continuousOn_susceptible.mono Icc_subset_Ici_self)
    (fun x hx => h.hasDerivAt_susceptible x hx.1) hJ.neg
  rw [intervalIntegral.integral_neg] at this
  linarith

-- Before the first time at which the incidence turns negative, the infected compartment keeps
-- its initial cases: if `β` is continuous on `[0, ∞)`, `T ≥ 0` and `J ≥ 0` on `[0, T]`, then
-- `I(T) ≥ I₀`. By the equation for `I`, `I(T) - I₀ = ∫₀ᵀ J - ∫₀ᵀ ∫₀ˢ (r + d)(s - η) J(η) dη ds`,
-- and the double integral is at most `(∫₀^∞ (r + d)) ∫₀ᵀ J ≤ ∫₀ᵀ J` (`outflow_bound`).
private lemma initial_le_infected_of_incidence_nonneg (h : IsSolution N I₀ β r d S I R D)
    (hβ : ContinuousOn β (Ici 0)) {T : ℝ} (hT : 0 ≤ T)
    (hJ : ∀ s ∈ Icc 0 T, 0 ≤ β s * S s * I s / N) : I₀ ≤ I T := by
  have hJc : ContinuousOn (fun t => β t * S t * I t / N) (Icc 0 T) :=
    (h.continuousOn_incidence hβ).mono Icc_subset_Ici_self
  have hk0 : ∀ s, 0 ≤ s → 0 ≤ r s + d s :=
    fun s hs => add_nonneg (h.recovery_nonneg s hs) (h.death_nonneg s hs)
  have hki : IntegrableOn (fun s => r s + d s) (Ioi 0) :=
    (h.integrableOn_recovery.add h.integrableOn_death).mono_set Ioi_subset_Ici_self
  obtain ⟨hQi, hQ⟩ := outflow_bound hT hk0 hki hJc hJ
  have hk1 : ∫ x in Ioi 0, (r x + d x) ≤ 1 := by
    rw [← integral_Ici_eq_integral_Ioi]
    exact h.integral_le_one
  have hJint : 0 ≤ ∫ s in 0..T, β s * S s * I s / N := intervalIntegral.integral_nonneg hT hJ
  have hJi : IntervalIntegrable (fun t => β t * S t * I t / N) volume 0 T :=
    (hJc.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun t => β t * S t * I t / N -
      ∫ η in 0..t, (r (t - η) + d (t - η)) * (β η * S η * I η / N)) hT
    (h.continuousOn_infected.mono Icc_subset_Ici_self)
    (fun x hx => h.hasDerivAt_infected x hx.1) (hJi.sub hQi)
  rw [intervalIntegral.integral_sub hJi hQi, h.infected_zero] at hFTC
  have hle : (∫ x in Ioi 0, (r x + d x)) * ∫ s in 0..T, β s * S s * I s / N ≤
      ∫ s in 0..T, β s * S s * I s / N := by
    simpa using mul_le_mul_of_nonneg_right hk1 hJint
  linarith

-- The first time `T` at which `I` vanishes would have `I ≥ 0`, hence `J ≥ 0`, on `[0, T]`, and so
-- `I(T) ≥ I₀ > 0` (`initial_le_infected_of_incidence_nonneg`).
private lemma infected_pos (h : IsSolution N I₀ β r d S I R D) (hβ : ContinuousOn β (Ici 0))
    (hβ0 : ∀ t, 0 ≤ t → 0 ≤ β t) (hS : ∀ t, 0 ≤ t → 0 ≤ S t) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    0 < I t₁ := by
  by_contra hneg
  replace hneg := not_lt.1 hneg
  have hIc : ContinuousOn I (Icc 0 t₁) := h.continuousOn_infected.mono Icc_subset_Ici_self
  set Z := Icc 0 t₁ ∩ I ⁻¹' Iic 0 with hZ
  have hZc : IsClosed Z := hIc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZne : Z.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hneg⟩
  have hZb : BddBelow Z := ⟨0, fun x hx => hx.1.1⟩
  have hTZ : sInf Z ∈ Z := hZc.csInf_mem hZne hZb
  set T := sInf Z with hT
  have hT0 : 0 ≤ T := hTZ.1.1
  have hITle : I T ≤ 0 := hTZ.2
  -- Before `T`, `I > 0`.
  have hbefore : ∀ s, 0 ≤ s → s < T → 0 < I s := by
    intro s hs hsT
    by_contra hns
    replace hns := not_lt.1 hns
    exact absurd (csInf_le hZb ⟨⟨hs, hsT.le.trans hTZ.1.2⟩, hns⟩) (not_le.2 hsT)
  have hTpos : 0 < T := by
    rcases eq_or_lt_of_le hT0 with h0 | h0
    · rw [← h0, h.infected_zero] at hITle
      linarith [h.initial_pos]
    · exact h0
  -- At `T`, `I ≥ 0` by continuity from the left.
  have hITge : 0 ≤ I T := by
    have hc : ContinuousWithinAt I (Ico 0 T) T :=
      (h.continuousOn_infected T hT0).mono (Ico_subset_Icc_self.trans Icc_subset_Ici_self)
    have : (𝓝[Ico 0 T] T).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hTpos]
      infer_instance
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs => (hbefore s hs.1 hs.2).le)
  have hJ : ∀ s ∈ Icc 0 T, 0 ≤ β s * S s * I s / N := by
    intro s hs
    have hIs : 0 ≤ I s := by
      rcases eq_or_lt_of_le hs.2 with hsT | hsT
      · rw [hsT]
        exact hITge
      · exact (hbefore s hs.1 hsT).le
    exact div_nonneg (mul_nonneg (mul_nonneg (hβ0 s hs.1) (hS s hs.1)) hIs) h.population_pos.le
  have := h.initial_le_infected_of_incidence_nonneg hβ hT0 hJ
  linarith [h.initial_pos]

-- **Initial cases stay infected.** For `β ≥ 0` continuous on `[0, ∞)`, `I₀ ≤ N` and every
-- `t ≥ 0`, `I(t) ≥ I₀`.
theorem initial_le_infected (h : IsSolution N I₀ β r d S I R D) (hβ : ContinuousOn β (Ici 0))
    (hβ0 : ∀ t, 0 ≤ t → 0 ≤ β t) (hI₀N : I₀ ≤ N) {t : ℝ} (ht : 0 ≤ t) : I₀ ≤ I t := by
  have hS : ∀ t, 0 ≤ t → 0 ≤ S t := fun t ht => by
    rw [h.susceptible_eq_mul_exp hβ ht, h.susceptible_zero]
    exact mul_nonneg (sub_nonneg.2 hI₀N) (Real.exp_pos _).le
  exact h.initial_le_infected_of_incidence_nonneg hβ ht fun s hs =>
    div_nonneg (mul_nonneg (mul_nonneg (hβ0 s hs.1) (hS s hs.1))
      (h.infected_pos hβ hβ0 hS hs.1).le) h.population_pos.le

/-- **Positivity in the SIRD model with time-distributed recovery and death rates** (Ghosh,
Volpert and Banerjee 2022). Let `(S, I, R, D)` solve the model in a population of size `N` with
`I₀` initial cases (`IsSolution N I₀ β r d S I R D`), for a transmission rate `β` that is
nonnegative and continuous on `[0, ∞)`, and let `I₀ ≤ N`. Then, at every time `t ≥ 0`,
`S(t) ≥ 0`, `I(t) > 0`, `R(t) ≥ 0` and `D(t) ≥ 0`.

Source: S. Ghosh, V. Volpert, M. Banerjee, *An epidemic model with time-distributed recovery and
death rates*, Bull. Math. Biol. 84 (2022), 78, Section 2.2. -/
theorem positivity (h : IsSolution N I₀ β r d S I R D) (hβ : ContinuousOn β (Ici 0))
    (hβ0 : ∀ t, 0 ≤ t → 0 ≤ β t) (hI₀N : I₀ ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S t ∧ 0 < I t ∧ 0 ≤ R t ∧ 0 ≤ D t := by
  have hS : ∀ t, 0 ≤ t → 0 ≤ S t := fun t ht => by
    rw [h.susceptible_eq_mul_exp hβ ht, h.susceptible_zero]
    exact mul_nonneg (sub_nonneg.2 hI₀N) (Real.exp_pos _).le
  have hI : ∀ t, 0 ≤ t → 0 < I t := fun t ht => h.infected_pos hβ hβ0 hS ht
  have hJ : ∀ t, 0 ≤ t → 0 ≤ β t * S t * I t / N := fun t ht =>
    div_nonneg (mul_nonneg (mul_nonneg (hβ0 t ht) (hS t ht)) (hI t ht).le) h.population_pos.le
  -- `R` and `D` are nondecreasing on `[0, ∞)`, as their derivatives are nonnegative there.
  have hmono : ∀ (k F : ℝ → ℝ), (∀ s, 0 ≤ s → 0 ≤ k s) → F 0 = 0 → ContinuousOn F (Ici 0) →
      (∀ t, 0 < t → HasDerivAt F (∫ η in 0..t, k (t - η) * (β η * S η * I η / N)) t) →
      0 ≤ F t := by
    intro k F hk hF0 hFc hF
    have hmon : MonotoneOn F (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t => ∫ η in 0..t, k (t - η) * (β η * S η * I η / N)) (convex_Ici 0) hFc
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Ici] at hx ⊢
        exact (hF x hx).hasDerivWithinAt
      · rw [interior_Ici] at hx
        refine intervalIntegral.integral_nonneg (le_of_lt hx) fun η hη => ?_
        exact mul_nonneg (hk _ (sub_nonneg.2 hη.2)) (hJ η hη.1)
    simpa [hF0] using hmon self_mem_Ici (mem_Ici.2 ht) ht
  exact ⟨hS t ht, hI t ht,
    hmono r R h.recovery_nonneg h.recovered_zero h.continuousOn_recovered h.hasDerivAt_recovered,
    hmono d D h.death_nonneg h.dead_zero h.continuousOn_dead h.hasDerivAt_dead⟩

-- The normalization `(r₀ + d₀) τ = 1`, under which every cohort has left by `τ`, is not needed.
/-- **SIRD model with time-distributed recovery and death rates for a fixed disease duration**
(Ghosh, Volpert and Banerjee 2022). Let `(S, I, R, D)` solve the model in a population of size `N`
with `I₀` initial cases (`IsSolution N I₀ β r d S I R D`), for recovery and death rates that are
constant up to a disease duration `τ > 0` and vanish from then on: `r(s) = r₀` and `d(s) = d₀` for
`0 ≤ s < τ`, and `r(s) = d(s) = 0` for `s ≥ τ`. Then, at every time `t ≥ τ`, with the incidence
`J = β S I / N`, `I'(t) = J(t) - (r₀ + d₀) ∫_{t-τ}^t J`, `R'(t) = r₀ ∫_{t-τ}^t J` and
`D'(t) = d₀ ∫_{t-τ}^t J`: recoveries and deaths come from the incidence of the last `τ` time units.

Source: S. Ghosh, V. Volpert, M. Banerjee, *An epidemic model with time-distributed recovery and
death rates*, Bull. Math. Biol. 84 (2022), 78, Section 2.3, (5)–(6). -/
theorem hasDerivAt_of_stepKernel (h : IsSolution N I₀ β r d S I R D) {r₀ d₀ τ : ℝ}
    (hτ : 0 < τ) (hr : ∀ s, 0 ≤ s → s < τ → r s = r₀) (hr' : ∀ s, τ ≤ s → r s = 0)
    (hd : ∀ s, 0 ≤ s → s < τ → d s = d₀) (hd' : ∀ s, τ ≤ s → d s = 0) {t : ℝ} (ht : τ ≤ t) :
    HasDerivAt I (β t * S t * I t / N -
        (r₀ + d₀) * ∫ η in (t - τ)..t, β η * S η * I η / N) t ∧
      HasDerivAt R (r₀ * ∫ η in (t - τ)..t, β η * S η * I η / N) t ∧
      HasDerivAt D (d₀ * ∫ η in (t - τ)..t, β η * S η * I η / N) t := by
  have ht0 : 0 < t := hτ.trans_le ht
  have hI : ∫ η in 0..t, (r (t - η) + d (t - η)) * (β η * S η * I η / N) =
      (r₀ + d₀) * ∫ η in (t - τ)..t, β η * S η * I η / N :=
    integral_stepKernel_mul (g := fun s => r s + d s) hτ.le ht
      (fun s hs hsτ => by rw [hr s hs hsτ, hd s hs hsτ])
      (fun s hs => by rw [hr' s hs, hd' s hs, add_zero])
  have hR : ∫ η in 0..t, r (t - η) * (β η * S η * I η / N) =
      r₀ * ∫ η in (t - τ)..t, β η * S η * I η / N :=
    integral_stepKernel_mul hτ.le ht hr hr'
  have hD : ∫ η in 0..t, d (t - η) * (β η * S η * I η / N) =
      d₀ * ∫ η in (t - τ)..t, β η * S η * I η / N :=
    integral_stepKernel_mul hτ.le ht hd hd'
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hI] using h.hasDerivAt_infected t ht0
  · simpa only [hR] using h.hasDerivAt_recovered t ht0
  · simpa only [hD] using h.hasDerivAt_dead t ht0

/-- **Transmission rate in the SIRD model with time-distributed recovery and death rates** (Ghosh,
Volpert and Banerjee 2022). Let `(S, I, R, D)` solve the model in a population of size `N` with
`I₀` initial cases (`IsSolution N I₀ β r d S I R D`), for a transmission rate `β` continuous on
`[0, ∞)`, and let `t ≥ 0` with `I(t) ≠ 0` and `S(t) ≠ 0`. Then, with the incidence
`J = β S I / N`, `β(t) = N J(t) / (I(t) (S(0) - ∫₀ᵗ J))`: the transmission rate is determined by
the incidence, the prevalence, the cumulative incidence and `S(0)`, whatever the kernels `r` and
`d`.

Source: S. Ghosh, V. Volpert, M. Banerjee, *An epidemic model with time-distributed recovery and
death rates*, Bull. Math. Biol. 84 (2022), 78, Section 6, Theorem 1, (12), which takes `S(0) = N`
and so has `N - ∫₀ᵗ J` in the denominator. -/
theorem transmissionRate_eq (h : IsSolution N I₀ β r d S I R D) (hβ : ContinuousOn β (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (hI : I t ≠ 0) (hS : S t ≠ 0) :
    β t = N * (β t * S t * I t / N) / (I t * (S 0 - ∫ η in 0..t, β η * S η * I η / N)) := by
  rw [← h.susceptible_eq_sub_integral hβ ht]
  have hN := h.population_pos.ne'
  field_simp

-- **Transmission rate from incidence and prevalence, at every time.** For `β ≥ 0` continuous on
-- `[0, ∞)`, `I₀ < N` and every `t ≥ 0`: `β(t) = N J(t) / (I(t) (S(0) - ∫₀ᵗ J))`.
theorem transmissionRate_eq_of_lt (h : IsSolution N I₀ β r d S I R D)
    (hβ : ContinuousOn β (Ici 0)) (hβ0 : ∀ t, 0 ≤ t → 0 ≤ β t) (hI₀N : I₀ < N) {t : ℝ}
    (ht : 0 ≤ t) :
    β t = N * (β t * S t * I t / N) / (I t * (S 0 - ∫ η in 0..t, β η * S η * I η / N)) := by
  have hS : 0 < S t := by
    rw [h.susceptible_eq_mul_exp hβ ht, h.susceptible_zero]
    exact mul_pos (sub_pos.2 hI₀N) (Real.exp_pos _)
  exact h.transmissionRate_eq hβ ht (h.positivity hβ hβ0 hI₀N.le ht).2.1.ne' hS.ne'

-- **Conservation of the population.** For `β` continuous on `[0, ∞)` and every `t ≥ 0`,
-- `S(t) + I(t) + R(t) + D(t) = N`.
theorem total_eq (h : IsSolution N I₀ β r d S I R D) (hβ : ContinuousOn β (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : S t + I t + R t + D t = N := by
  have hJ := h.continuousOn_incidence hβ
  -- Both outflow integrals exist, so the outflow from `I` is the sum of recoveries and deaths.
  have hsplit : ∀ x, 0 ≤ x →
      ∫ η in 0..x, (r (x - η) + d (x - η)) * (β η * S η * I η / N) =
        (∫ η in 0..x, r (x - η) * (β η * S η * I η / N)) +
          ∫ η in 0..x, d (x - η) * (β η * S η * I η / N) := by
    intro x hx
    have hJx : ContinuousOn (fun η => β η * S η * I η / N) (uIcc 0 x) :=
      hJ.mono (by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self)
    have hker : ∀ k : ℝ → ℝ, IntegrableOn k (Ici 0) →
        IntervalIntegrable (fun η => k (x - η) * (β η * S η * I η / N)) volume 0 x := by
      intro k hk
      have hk' : IntervalIntegrable k volume 0 x := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
        exact hk.mono_set Icc_subset_Ici_self
      have hrefl := hk'.symm.comp_sub_left x
      rw [sub_self, sub_zero] at hrefl
      exact hrefl.mul_continuousOn hJx
    rw [← intervalIntegral.integral_add (hker r h.integrableOn_recovery)
      (hker d h.integrableOn_death)]
    exact intervalIntegral.integral_congr fun η _ => by ring
  have hconst := eq_of_hasDerivAt_zero (f := fun u => S u + I u + R u + D u) ht
    ((((h.continuousOn_susceptible.add h.continuousOn_infected).add
      h.continuousOn_recovered).add h.continuousOn_dead).mono Icc_subset_Ici_self)
    (fun x hx => by
      have hsum := (((h.hasDerivAt_susceptible x hx.1).add
        (h.hasDerivAt_infected x hx.1)).add (h.hasDerivAt_recovered x hx.1)).add
        (h.hasDerivAt_dead x hx.1)
      rw [hsplit x hx.1.le] at hsum
      convert hsum using 1
      ring)
  simp only [h.susceptible_zero, h.infected_zero, h.recovered_zero, h.dead_zero] at hconst
  linarith

-- **Infected individuals** (Ghosh, Volpert and Banerjee 2022, (1), with the initial cases). For
-- `β` continuous on `[0, ∞)` and every `t ≥ 0`, `I(t) = I₀ + ∫₀ᵗ J - R(t) - D(t)`.
theorem infected_eq (h : IsSolution N I₀ β r d S I R D) (hβ : ContinuousOn β (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : I t = I₀ + (∫ η in 0..t, β η * S η * I η / N) - R t - D t := by
  have htotal := h.total_eq hβ ht
  have hS := h.susceptible_eq_sub_integral hβ ht
  rw [h.susceptible_zero] at hS
  linarith

end IsSolution

end Domains.Biology.Epidemiology.DistributedRecoverySIRD
