/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.ConditionalProbability

/-! # Missing information of controllable Markov kernels -/

@[expose] public section

namespace WantedExt.Biology.BayesianMissingInformationWanted

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal BigOperators

/-- For finite sets of actions `A` and states `S`, a true kernel `Θ` and a model kernel `Φ`
whose rows `Θ_{as·}` and `Φ_{as·}` are probability vectors on `S`, the missing information in
bits is `I_M(Θ‖Φ) = ∑_a ∑_s D(Θ_{as·}‖Φ_{as·})`, where
`D(p‖q) = ∑_{s'} p(s') log₂(p(s') / q(s')) ∈ [0, ∞]`. A term with `p(s') = 0` counts `0`, and an
outcome with `p(s') > 0 = q(s')` makes the divergence `∞`.

Little and Sommer (2013, Eqs. 2–3, after Pfaffelhuber 1972) define `I_M` by this sum for kernels
with rows in the probability simplex and state no convention for zero model entries. -/
noncomputable def missingInformation {A S : Type*} [Fintype A] [Fintype S]
    (Θ Φ : A → S → PMF S) : ℝ≥0∞ :=
  ∑ a, ∑ s, (crossEntropy (Θ a s) (Φ a s) - ENNReal.ofReal (shannonEntropy (Θ a s)))

/-- For a measure `μ` on `Ω`, a random kernel `ω ↦ Θ(ω)` and a model `Φ`, the integral
`∫ I_M(Θ(ω)‖Φ) dμ(ω) ∈ [0, ∞]` (the lower integral when the integrand is not measurable). For a
probability law `μ` it is the expected missing information; Little and Sommer (2013, Theorem 1)
use it for the posterior law of `Θ` given the data, `E_{Θ|d}[I_M(Θ‖Φ)]`. -/
noncomputable def expectedMissingInformation {Ω A S : Type*} [MeasurableSpace Ω]
    [Fintype A] [Fintype S] (μ : Measure Ω) (Θ : Ω → A → S → PMF S)
    (Φ : A → S → PMF S) : ℝ≥0∞ :=
  ∫⁻ ω, missingInformation (Θ ω) Φ ∂μ

/-- For a measure `μ` on `Ω`, a random kernel `Θ`, an action `a` and a state `s`, the measure
`B ↦ ∫ Θ(ω)_{as·}(B) dμ(ω)` on `S` when `ω ↦ Θ(ω)_{as·}` is measurable, or more generally agrees
`μ`-almost everywhere with a measurable map; otherwise the zero measure if `μ = 0`, and, if
`μ ≠ 0`, a fixed measure on `S` that the definition leaves unspecified. For the posterior it is
the posterior predictive law of the next state, whose singleton values, for measurable rows and
singletons as in the theorem, are `p(s' | a, s, d) = E[Θ_{ass'} | d]`, which Little and Sommer
(2013, Section 2.3, Eq. 5) give as the Bayesian estimate. -/
noncomputable def predictiveNextState {Ω A S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (μ : Measure Ω) (Θ : Ω → A → S → PMF S)
    (a : A) (s : S) : Measure S :=
  μ.bind (fun ω => (Θ ω a s).toMeasure)


section Proof

variable {Ω S : Type*} [MeasurableSpace Ω]

private theorem measurable_entry [MeasurableSpace S] [MeasurableSingletonClass S] {θ : Ω → PMF S}
    (hθ : Measurable fun ω => (θ ω).toMeasure)
    (s' : S) : Measurable fun ω => θ ω s' := by
  have h : Measurable fun ω => (θ ω).toMeasure {s'} :=
    (Measure.measurable_coe (measurableSet_singleton s')).comp hθ
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s')] using h

private theorem measurable_crossEntropy [Fintype S] {θ : Ω → PMF S}
    (hθ : ∀ s', Measurable fun ω => θ ω s') (q : PMF S) :
    Measurable fun ω => crossEntropy (θ ω) q := by
  simp only [crossEntropy]
  exact Finset.measurable_sum _ fun s' _ => (hθ s').mul_const _

private theorem measurable_entropy [Fintype S] {θ : Ω → PMF S}
    (hθ : ∀ s', Measurable fun ω => θ ω s') :
    Measurable fun ω => ENNReal.ofReal (shannonEntropy (θ ω)) := by
  simp only [shannonEntropy]
  refine ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun s' _ => ?_).div_const _)
  exact Real.continuous_negMulLog.measurable.comp (hθ s').ennreal_toReal

private theorem crossEntropy_self [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : PMF S) :
    crossEntropy p p = ENNReal.ofReal (shannonEntropy p) :=
  (crossEntropy_eq_shannonEntropy_iff p p).2 rfl

/-- The expected cross-entropy of `q` relative to a random law `θ` is the cross-entropy of `q`
relative to the mean law `p`. -/
private theorem lintegral_crossEntropy [Fintype S] {μ : Measure Ω} {θ : Ω → PMF S} {p : PMF S}
    (hθ : ∀ s', Measurable fun ω => θ ω s') (hp : ∀ s', p s' = ∫⁻ ω, θ ω s' ∂μ) (q : PMF S) :
    ∫⁻ ω, crossEntropy (θ ω) q ∂μ = crossEntropy p q := by
  simp only [crossEntropy]
  rw [lintegral_finsetSum _ fun s' _ => (hθ s').mul_const _]
  exact Finset.sum_congr rfl fun s' _ => by rw [lintegral_mul_const _ (hθ s'), hp]

private theorem lintegral_entropy_le [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : Measure Ω} {θ : Ω → PMF S} {p : PMF S}
    (hθ : ∀ s', Measurable fun ω => θ ω s') (hp : ∀ s', p s' = ∫⁻ ω, θ ω s' ∂μ) :
    ∫⁻ ω, ENNReal.ofReal (shannonEntropy (θ ω)) ∂μ ≤ crossEntropy p p := by
  rw [← lintegral_crossEntropy hθ hp p]
  exact lintegral_mono fun ω => shannonEntropy_le_crossEntropy _ _

/-- The expected divergence of `q` from a random law `θ` with mean `p` is the cross-entropy of
`q` relative to `p` minus the expected entropy of `θ`, which does not depend on `q`. -/
private theorem lintegral_rowDivergence [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : Measure Ω} {θ : Ω → PMF S} {p : PMF S}
    (hθ : ∀ s', Measurable fun ω => θ ω s') (hp : ∀ s', p s' = ∫⁻ ω, θ ω s' ∂μ) (q : PMF S) :
    ∫⁻ ω, (crossEntropy (θ ω) q - ENNReal.ofReal (shannonEntropy (θ ω))) ∂μ =
      crossEntropy p q - ∫⁻ ω, ENNReal.ofReal (shannonEntropy (θ ω)) ∂μ := by
  have hfin : ∫⁻ ω, ENNReal.ofReal (shannonEntropy (θ ω)) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((lintegral_entropy_le hθ hp).trans (crossEntropy_self p).le)
  rw [lintegral_sub (measurable_entropy hθ) hfin
    (ae_of_all _ fun ω => shannonEntropy_le_crossEntropy _ _), lintegral_crossEntropy hθ hp]

/-- Termwise inequalities between two finite sums with a finite smaller sum are equalities when
the sums are equal. -/
private theorem eq_of_sum_eq_of_le {ι : Type*} {s : Finset ι} {f g : ι → ℝ≥0∞}
    (hle : ∀ i ∈ s, f i ≤ g i) (hfin : ∑ i ∈ s, f i ≠ ∞)
    (heq : ∑ i ∈ s, g i = ∑ i ∈ s, f i) : ∀ i ∈ s, g i = f i := by
  classical
  intro i hi
  by_contra hne
  have hlt : f i < g i := lt_of_le_of_ne (hle i hi) (Ne.symm hne)
  have hrest : ∑ j ∈ s.erase i, f j ≠ ∞ :=
    ne_top_of_le_ne_top hfin (Finset.sum_le_sum_of_subset (Finset.erase_subset i s))
  have hlt' : ∑ j ∈ s, f j < ∑ j ∈ s, g j := by
    rw [← Finset.add_sum_erase s f hi, ← Finset.add_sum_erase s g hi]
    calc f i + ∑ j ∈ s.erase i, f j < g i + ∑ j ∈ s.erase i, f j :=
          ENNReal.add_lt_add_right hrest hlt
      _ ≤ g i + ∑ j ∈ s.erase i, g j := by
          gcongr with j hj
          exact hle j (Finset.mem_of_mem_erase hj)
  exact hlt'.ne' heq

end Proof

/-- **The mean kernel uniquely minimizes expected missing information.** For finite sets of
actions `A` and states `S`, with every singleton of `S` measurable, let `μ` be a probability
measure on `Ω` and `Θ` a random controllable Markov kernel whose row laws `ω ↦ Θ(ω)_{as·}` are
measurable. The coordinatewise mean `Θ̂_{ass'} = ∫ Θ(ω)_{ass'} dμ(ω)` is a kernel; its expected
missing information `∫ I_M(Θ(ω)‖Θ̂) dμ(ω)` is finite and at most that of every model `Φ`, with
equality only for `Φ = Θ̂`; and its rows are the mixtures `B ↦ ∫ Θ(ω)_{as·}(B) dμ(ω)`.

Row by row, the expected divergence is the cross-entropy of the model relative to the mean row
minus an expected entropy that does not depend on the model, and Gibbs' inequality gives the
minimizer. For the posterior law of `Θ` this is `posteriorMean_unique_minimizer`.

Source: D. Y. Little and F. T. Sommer, "Learning and exploration in action-perception loops",
Frontiers in Neural Circuits 7 (2013), 37, Theorem 1 and its proof in Appendix A1 (the posterior
mean is the minimizer), read on PubMed Central (PMC3619626),
https://doi.org/10.3389/fncir.2013.00037. Derived here, beyond the source: the extension from the
posterior to an arbitrary probability measure `μ`, the finiteness of the minimum, and that the
rows of the mean are the mixtures of the row laws. -/
public theorem mean_unique_minimizer {Ω A S : Type*} [MeasurableSpace Ω] [Fintype A] [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Θ : Ω → A → S → PMF S) (hΘ : ∀ a s, Measurable (fun ω => (Θ ω a s).toMeasure)) :
    ∃ estimate : A → S → PMF S,
      (∀ a s s', (estimate a s s').toReal = ∫ ω, (Θ ω a s s').toReal ∂μ) ∧
      expectedMissingInformation μ Θ estimate < ∞ ∧
      (∀ Φ : A → S → PMF S,
        expectedMissingInformation μ Θ estimate ≤ expectedMissingInformation μ Θ Φ ∧
        (expectedMissingInformation μ Θ Φ = expectedMissingInformation μ Θ estimate ↔
          Φ = estimate)) ∧
      (∀ a s, predictiveNextState μ Θ a s = (estimate a s).toMeasure) := by
  classical
  have hent : ∀ a s s', Measurable fun ω => Θ ω a s s' := fun a s => measurable_entry (hΘ a s)
  have hsum : ∀ a s, ∑ s', ∫⁻ ω, Θ ω a s s' ∂μ = 1 := by
    intro a s
    have hone : ∀ ω, ∑ s', Θ ω a s s' = 1 := fun ω => by
      have h := PMF.tsum_coe (Θ ω a s)
      rwa [tsum_fintype] at h
    rw [← lintegral_finsetSum _ fun s' _ => hent a s s']
    simp only [hone, lintegral_one, measure_univ]
  obtain ⟨estimate, hest⟩ : ∃ e : A → S → PMF S,
      ∀ a s s', e a s s' = ∫⁻ ω, Θ ω a s s' ∂μ :=
    ⟨fun a s => PMF.ofFintype _ (hsum a s), fun _ _ _ => rfl⟩
  -- The expected missing information splits into rows, each a cross-entropy against the
  -- μ mean minus a term that does not depend on the model.
  have hrow : ∀ Φ : A → S → PMF S, expectedMissingInformation μ Θ Φ =
      ∑ a, ∑ s, (crossEntropy (estimate a s) (Φ a s) -
        ∫⁻ ω, ENNReal.ofReal (shannonEntropy (Θ ω a s)) ∂μ) := by
    intro Φ
    have hmeas : ∀ a s, Measurable fun ω =>
        crossEntropy (Θ ω a s) (Φ a s) - ENNReal.ofReal (shannonEntropy (Θ ω a s)) :=
      fun a s => (measurable_crossEntropy (hent a s) _).sub (measurable_entropy (hent a s))
    simp only [expectedMissingInformation, missingInformation]
    rw [lintegral_finsetSum _ fun a _ => Finset.measurable_sum _ fun s _ => hmeas a s]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lintegral_finsetSum _ fun s _ => hmeas a s]
    exact Finset.sum_congr rfl fun s _ => lintegral_rowDivergence (hent a s) (hest a s) _
  have hh : ∀ a s, ∫⁻ ω, ENNReal.ofReal (shannonEntropy (Θ ω a s)) ∂μ ≤
      crossEntropy (estimate a s) (estimate a s) :=
    fun a s => lintegral_entropy_le (hent a s) (hest a s)
  have hgibbs : ∀ a s (q : PMF S),
      crossEntropy (estimate a s) (estimate a s) ≤ crossEntropy (estimate a s) q := by
    intro a s q
    rw [crossEntropy_self]
    exact shannonEntropy_le_crossEntropy _ _
  have hfin : expectedMissingInformation μ Θ estimate < ∞ := by
    rw [hrow]
    refine ENNReal.sum_lt_top.2 fun a _ => ENNReal.sum_lt_top.2 fun s _ => ?_
    refine lt_of_le_of_lt tsub_le_self ?_
    rw [crossEntropy_self]
    exact ENNReal.ofReal_lt_top
  refine ⟨estimate, ?_, hfin, ?_, ?_⟩
  · intro a s s'
    rw [hest, integral_toReal (hent a s s').aemeasurable
      (ae_of_all _ fun ω => lt_top_iff_ne_top.2 (PMF.apply_ne_top _ _))]
  · intro Φ
    have hle : ∀ a s, crossEntropy (estimate a s) (estimate a s) -
          ∫⁻ ω, ENNReal.ofReal (shannonEntropy (Θ ω a s)) ∂μ ≤
        crossEntropy (estimate a s) (Φ a s) -
          ∫⁻ ω, ENNReal.ofReal (shannonEntropy (Θ ω a s)) ∂μ :=
      fun a s => tsub_le_tsub_right (hgibbs a s _) _
    refine ⟨?_, ⟨fun heq => ?_, fun h => h ▸ rfl⟩⟩
    · rw [hrow, hrow]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s _ => hle a s
    · have hfin' := hfin
      rw [hrow] at hfin' heq
      rw [hrow] at heq
      rw [← Fintype.sum_prod_type'] at hfin' heq
      rw [← Fintype.sum_prod_type'] at heq
      have hterm := eq_of_sum_eq_of_le (s := Finset.univ) (fun x _ => hle x.1 x.2) hfin'.ne heq
      funext a s
      have h1 := hterm (a, s) (Finset.mem_univ _)
      have hce : crossEntropy (estimate a s) (Φ a s) =
          crossEntropy (estimate a s) (estimate a s) := by
        rw [← tsub_add_cancel_of_le ((hh a s).trans (hgibbs a s (Φ a s))), h1,
          tsub_add_cancel_of_le (hh a s)]
      exact (crossEntropy_eq_shannonEntropy_iff _ _).1 (hce.trans (crossEntropy_self _))
  · intro a s
    ext B hB
    rw [predictiveNextState, Measure.bind_apply hB (hΘ a s).aemeasurable]
    simp only [PMF.toMeasure_apply_fintype, Set.indicator_apply]
    rw [lintegral_finsetSum _ fun s' _ => by
      by_cases h : s' ∈ B
      · simpa only [h, ↓reduceIte] using hent a s s'
      · simp only [h, ↓reduceIte]
        exact measurable_const]
    refine Finset.sum_congr rfl fun s' _ => ?_
    by_cases h : s' ∈ B <;> simp [h, hest]

-- The statement is kept as it was posed. Its proof, from `mean_unique_minimizer`, uses neither
-- `hdata`, the measurability of the observation event, nor the nonemptiness of `A` and `S`.
set_option linter.unusedVariables false in
/-- **The Bayesian estimate uniquely minimizes posterior expected missing information.**
For finite nonempty state and action spaces, let `Θ` be a random controllable Markov
kernel on a probability space with prior `prior`. Each row is a probability mass function.
Condition on the directly observed transition list being `d`. The observation event must
be measurable and have positive prior probability, the transition row laws must be
measurable, and every singleton of the state space is measurable; these conditions make the
conditional expectations and predictive mixtures well defined. No independence between rows
or finite-support prior is assumed.

The coordinatewise posterior mean is a valid kernel, uniquely minimizes the posterior
expectation of the unweighted sum of row divergences in bits, and its rows are the posterior
predictive next-state laws. In particular, its entries are the predictive singleton
probabilities. The minimum is finite, including when some mean entries are zero.

Source: D. Y. Little and F. T. Sommer, "Learning and exploration in action-perception loops",
Frontiers in Neural Circuits 7 (2013), 37, Sections 2.1–2.3, Eqs. 2–5, Theorem 1 and
Appendix A1, https://doi.org/10.3389/fncir.2013.00037. -/
@[nolint unusedArguments]
public theorem posteriorMean_unique_minimizer {Ω A S : Type*}
    [MeasurableSpace Ω] [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (prior : Measure Ω) [IsProbabilityMeasure prior] (Θ : Ω → A → S → PMF S)
    (observed : Ω → List (A × S × S)) (d : List (A × S × S))
    (hdata : MeasurableSet {ω | observed ω = d})
    (hevidence : prior {ω | observed ω = d} ≠ 0)
    (hΘ : ∀ a s, Measurable (fun ω => (Θ ω a s).toMeasure)) :
    let posterior := prior[|{ω | observed ω = d}]
    IsProbabilityMeasure posterior ∧
    ∃ estimate : A → S → PMF S,
      (∀ a s s', (estimate a s s').toReal = ∫ ω, (Θ ω a s s').toReal ∂posterior) ∧
      expectedMissingInformation posterior Θ estimate < ∞ ∧
      (∀ Φ : A → S → PMF S,
        expectedMissingInformation posterior Θ estimate ≤
          expectedMissingInformation posterior Θ Φ ∧
        (expectedMissingInformation posterior Θ Φ =
          expectedMissingInformation posterior Θ estimate ↔ Φ = estimate)) ∧
      (∀ a s, predictiveNextState posterior Θ a s = (estimate a s).toMeasure) := by
  intro posterior
  have hprob : IsProbabilityMeasure posterior := cond_isProbabilityMeasure hevidence
  exact ⟨hprob, mean_unique_minimizer posterior Θ hΘ⟩

end WantedExt.Biology.BayesianMissingInformationWanted
