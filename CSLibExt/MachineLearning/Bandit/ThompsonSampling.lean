/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import CSLibExt.MachineLearning.Bayesian.BetaBinomial
public import Mathlib.Probability.Independence.Basic

/-! # Thompson allocation for Bernoulli experiments -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k t : ℕ}

/-- **Success count for a Bernoulli arm.** The number of rounds in a finite history in which
arm $i$ was played and the observed reward was $1$.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*,
corrected author copy, §1.2, Algorithm 1. -/
noncomputable def successCount (i : Fin k) (h : History k t) : ℕ :=
  (univ.filter fun s ↦ (h s).1 = i ∧ (h s).2 = 1).card

theorem successCount_le_pullCount (i : Fin k) (h : History k t) :
    successCount i h ≤ pullCount i h := by
  apply card_le_card
  intro s hs
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.1⟩

@[fun_prop] theorem measurable_successCount (i : Fin k) :
    Measurable (successCount i : History k t → ℕ) := by
  change Measurable fun h : History k t ↦ (univ.filter fun s ↦ (h s).1 = i ∧ (h s).2 = 1).card
  simp_rw [card_filter]
  exact Finset.measurable_sum _ fun s _ ↦ Measurable.ite
    (((measurable_pi_apply s).fst (measurableSet_singleton i)).inter
      ((measurable_pi_apply s).snd (measurableSet_singleton (1 : ℝ))))
    measurable_const measurable_const

/-- **Independent Beta draws for Bernoulli Thompson allocation.** For each arm $i$, let $n_i$
be its number of pulls in a finite history and $s_i$ its number of observed rewards equal to $1$.
The joint sampling measure is the product of the laws $\mathrm{Beta}(1+s_i,1+n_i-s_i)$.
The policy counts every reward other than $1$ as a failure on nonbinary histories.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*,
corrected author copy, §1.2, Algorithm 1 (binary rewards). -/
noncomputable def thompsonDraw (h : History k t) : Measure (Fin k → ℝ) :=
  Measure.pi fun i ↦ betaMeasure (1 + successCount i h) (1 + (pullCount i h - successCount i h : ℕ))

instance instIsProbabilityMeasureThompsonDraw (h : History k t) :
    IsProbabilityMeasure (thompsonDraw h) := by
  unfold thompsonDraw
  let (i : Fin k) := isProbabilityMeasureBeta (α := 1 + successCount i h)
    (β := 1 + (pullCount i h - successCount i h : ℕ)) (by positivity) (by positivity)
  infer_instance

theorem measurable_thompsonDraw : Measurable (thompsonDraw : History k t → _) := by
  let f (c : Fin k → ℕ × ℕ) := Measure.pi fun i ↦
    betaMeasure (1 + (c i).1) (1 + ((c i).2 - (c i).1 : ℕ))
  let c (h : History k t) (i : Fin k) := (successCount i h, pullCount i h)
  have hc : Measurable c := measurable_pi_iff.2 fun i ↦
    (measurable_successCount i).prodMk (measurable_pullCount i)
  change Measurable (f ∘ c)
  exact (measurable_of_countable f).comp hc

theorem thompsonDraw_eq_pi_posterior (h : History k t) :
    haveI := isProbabilityMeasureBeta (α := 1) (β := 1) zero_lt_one zero_lt_one
    thompsonDraw h = Measure.pi fun i ↦
      ((Bayesian.binomialKernel (pullCount i h))†(betaMeasure 1 1)) (successCount i h) := by
  let := isProbabilityMeasureBeta (α := 1) (β := 1) zero_lt_one zero_lt_one
  simp only [Bayesian.posterior_binomialKernel_betaMeasure zero_lt_one zero_lt_one
    (successCount_le_pullCount _ _), thompsonDraw]

theorem thompsonDraw_predictive (h : History k t) (i : Fin k) :
    (Bayesian.binomialKernel 1 ∘ₘ (thompsonDraw h).map (Function.eval i)) {1} =
      ENNReal.ofReal ((1 + successCount i h) / (2 + pullCount i h)) := by
  let := isProbabilityMeasureBeta (α := 1) (β := 1) zero_lt_one zero_lt_one
  rw [thompsonDraw_eq_pi_posterior, (measurePreserving_eval _ i).map_eq]
  simpa only [one_add_one_eq_two] using Bayesian.posterior_predictive_betaMeasure (a := 1) (b := 1)
    zero_lt_one zero_lt_one (successCount_le_pullCount i h)

/-- **Maximizer of the Thompson scores.** For a nonempty finite set of arms with a real score
for each arm, select a maximizing arm using a fixed choice among tied maximizers.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*,
corrected author copy, §1.2, Algorithm 1 (maximization). -/
noncomputable def thompsonWinner [NeZero k] (q : Fin k → ℝ) : Fin k :=
  let b := fun i ↦ if ∀ j, q j ≤ q i then true else false
  if h : ∃ i, b i = true then h.choose else 0

theorem measurable_thompsonWinner [NeZero k] : Measurable (thompsonWinner (k := k)) := by
  let f (b : Fin k → Bool) := if h : ∃ i, b i = true then h.choose else (0 : Fin k)
  change Measurable (f ∘ fun (q : Fin k → ℝ) (i : Fin k) ↦ if ∀ j, q j ≤ q i then true else false)
  apply (measurable_of_countable f).comp
  refine measurable_pi_iff.2 fun i ↦ Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_setOfPred.mpr (Measurable.forall fun j ↦
    measurableSet_setOfPred.mp (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)))

private theorem le_thompsonWinner [NeZero k] (q : Fin k → ℝ) (j : Fin k) :
    q j ≤ q (thompsonWinner q) := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' (s := (univ : Finset (Fin k))) univ_nonempty q
  have hex : ∃ i : Fin k, (if ∀ j, q j ≤ q i then true else false) = true := by
    refine ⟨i, ite_eq_left fun j ↦ ?_⟩
    simpa only [hi] using (le_sup' q (mem_univ j))
  simp only [thompsonWinner, dite_eq_left hex]
  exact (show ∀ l, q l ≤ q hex.choose from by simpa using hex.choose_spec) j

/-- **Bernoulli Thompson sampling policy.** After a finite history on a nonempty set of arms,
sample their success probabilities independently from their Beta laws, starting from independent
$\mathrm{Beta}(1,1)$ priors. Play a maximizer of the sampled values, with a fixed tie rule.
For each arm, observed rewards equal to $1$ are successes and all others are counted as failures.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*,
corrected author copy, §1.2, Algorithm 1 (binary rewards). -/
noncomputable def thompsonSampling [NeZero k] : Policy k where
  kernel t := ⟨fun h : History k t ↦ (thompsonDraw h).map thompsonWinner,
    (Measure.measurable_map _ measurable_thompsonWinner).comp measurable_thompsonDraw⟩
  isMarkovKernel_kernel t := ⟨fun h : History k t ↦
    (Measure.isProbabilityMeasure_map_iff measurable_thompsonWinner.aemeasurable).2
      (instIsProbabilityMeasureThompsonDraw h)⟩

/-- **No ties between Thompson draws.** After any finite history, the independently sampled
Beta parameters of distinct arms are almost surely different, including when the arms have
identical success and failure counts.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*,
corrected author copy, §1.2, Algorithm 1 (independent Beta draws and maximization); the source
does not state that ties have probability zero. -/
theorem thompsonDraw_ae_injective (h : History k t) :
    ∀ᵐ q ∂thompsonDraw h, Function.Injective q := by
  let μ (i : Fin k) := betaMeasure (1 + successCount i h)
    (1 + (pullCount i h - successCount i h : ℕ))
  let (i : Fin k) : IsProbabilityMeasure (μ i) :=
    isProbabilityMeasureBeta (by positivity) (by positivity)
  let (i : Fin k) : NullSingletonClass (μ i) := by unfold μ betaMeasure; infer_instance
  have hind : iIndepFun (fun i (q : Fin k → ℝ) ↦ q i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have hpair (i j : Fin k) (hij : i ≠ j) : ∀ᵐ q ∂Measure.pi μ, q i ≠ q j := by
    rw [ae_iff]
    have hm := (hind.indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    rw [(measurePreserving_eval μ i).map_eq, (measurePreserving_eval μ j).map_eq] at hm
    have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
    have hz := congrArg (fun m : Measure (ℝ × ℝ) ↦ m {p | p.1 = p.2}) hm
    rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hD,
      Measure.prod_apply hD] at hz
    simpa [Set.preimage, not_not] using hz
  change ∀ᵐ q ∂Measure.pi μ, ∀ ⦃i j⦄, q i = q j → i = j
  refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ ↦ hij
  · filter_upwards [hpair i j hij] with q hq h using (hq h).elim

/-- **Probability matching in Bernoulli Thompson allocation.** At any history on a nonempty
finite set of arms, the probability of assigning the next observation to arm $i$ equals the
product Beta law's probability that its parameter is strictly greater than every other arm's.
An arm with $s$ successes and $f$ failures has parameter law $\mathrm{Beta}(1+s,1+f)$; every
reward other than $1$ counts as a failure.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*,
corrected author copy, §1.2. -/
theorem thompsonSampling_probability_matching [NeZero k] (h : History k t) (i : Fin k) :
    (thompsonSampling.kernel t h) {i} = (thompsonDraw h) {q | ∀ j, j ≠ i → q j < q i} := by
  change (thompsonDraw h).map thompsonWinner {i} = _
  rw [Measure.map_apply measurable_thompsonWinner (measurableSet_singleton i)]
  apply measure_congr
  filter_upwards [thompsonDraw_ae_injective h] with q hq
  change thompsonWinner q = i ↔ ∀ j, j ≠ i → q j < q i
  constructor
  · rintro rfl j hj
    exact lt_of_le_of_ne (le_thompsonWinner q j) (fun he ↦ hj (hq he))
  · intro hi
    by_contra hne
    exact (hi _ hne).not_ge (le_thompsonWinner q i)

/-- **Conditional allocation in the canonical experiment.** Under the canonical history law of
any stochastic environment with a nonempty finite set of arms and the Bernoulli Thompson policy,
the conditional chance of assigning arm $i$ in a given round, given the preceding history, is
almost surely the probability under the independent Beta draws that arm $i$ is strictly best.
For each arm the shape parameters are one plus its success and failure counts, respectively;
rewards other than $1$ count as failures.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*,
corrected author copy, §1.2 (probability matching in the Bernoulli model; the source does not
state the conditional-law formulation for arbitrary reward laws). -/
theorem condDistrib_thompsonSampling [NeZero k] (ν : StochasticBandit k) {n : ℕ} (u : Fin n)
    (i : Fin k) :
    let P := canonicalLaw ν thompsonSampling n
    ∀ᵐ h ∂canonicalLaw ν thompsonSampling u,
      condDistrib (fun H : History k n ↦ (H u).1) (Fin.take u u.isLt.le) P h {i} =
        thompsonDraw h {q | ∀ j, j ≠ i → q j < q i} := by
  let P := canonicalLaw ν thompsonSampling n
  have hm : P.map id = P := Measure.map_id
  have hc := ((map_eq_canonicalLaw_iff ν thompsonSampling P (H := id) measurable_id).mp hm u).1
  change condDistrib (fun H : History k n ↦ (H u).1) (Fin.take u u.isLt.le) P
    =ᵐ[P.map (Fin.take u u.isLt.le)] thompsonSampling.kernel u at hc
  rw [map_take_canonicalLaw ν thompsonSampling u.isLt.le] at hc
  filter_upwards [hc] with h hh
  rw [hh, thompsonSampling_probability_matching]

end Cslib.MachineLearning.Bandit
