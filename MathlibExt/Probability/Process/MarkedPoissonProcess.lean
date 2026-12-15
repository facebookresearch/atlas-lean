/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.FinitePoissonMarking
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.MarkedPoisson
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Probability.Independence.Process.Basic
import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Finite marked Poisson event streams

A positive-rate Poisson process whose points receive independent marks in a finite type gives a
chronologically ordered event stream. The events carrying distinct marks form independent Poisson
counting processes. Applying a fixed update for each mark gives the uniformized finite-state
continuous-time Markov chain whose generator is the sum of the marked update generators.

## Main definitions

* `ProbabilityTheory.MarkedPoissonProcess.EventStream`: chronological marked event streams.
* `ProbabilityTheory.MarkedPoissonProcess.markPMF`: the categorical mark distribution obtained by
  normalizing the channel rates.
* `ProbabilityTheory.MarkedPoissonProcess.inputMeasure`: independent exponential interarrivals and
  categorical marks.
* `ProbabilityTheory.MarkedPoissonProcess.eventStream`: the marked arrival stream.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPoissonProcess

variable {E S Ω : Type*}

/-- **Finite marked event streams.** An infinite sequence of nonnegative event times and marks.
The intended streams have positive strictly increasing times and finitely many events in every
bounded interval.

Source: introduced here for the finite marked Poisson construction. -/
abbrev EventStream (E : Type*) := ℕ → ℝ≥0 × E

/-- **Total channel rate.** The sum of the rates of all marks in a finite channel type.

Source: introduced here for the finite marked Poisson construction. -/
noncomputable def totalRate [Fintype E] (rate : E → ℝ≥0) : ℝ≥0 :=
  ∑ e, rate e

/-- **Categorical law of a Poisson mark.** When the total rate is positive, mark `e` has probability
`rate e / ∑ f, rate f`.

Source: introduced here by normalizing the finite family of rates. -/
noncomputable def markPMF [Fintype E] (rate : E → ℝ≥0) (hR : 0 < totalRate rate) : PMF E :=
  PMF.ofFintype (fun e => ENNReal.ofReal ((rate e : ℝ) / totalRate rate)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [← Finset.sum_div, show (∑ e, (rate e : ℝ)) = (totalRate rate : ℝ) by
          simp [totalRate], div_self]
      · exact ENNReal.ofReal_one
      · exact_mod_cast hR.ne'
    · intro e _
      positivity)

/-- **Canonical input space for a finite marked Poisson process.** A real interarrival sequence
paired with a mark sequence.

Source: introduced here for the canonical product construction. -/
abbrev Input (E : Type*) := (ℕ → ℝ) × (ℕ → E)

/-- **Canonical law of a finite marked Poisson process.** The interarrivals are independent
exponentials of rate `∑ e, rate e`; independently, the marks are i.i.d. with categorical law
`rate e / ∑ f, rate f`.

Source: introduced here as the product law of the interarrival and mark sequences. -/
noncomputable def inputMeasure [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    Measure (Input E) :=
  (Measure.infinitePi fun _ : ℕ => expMeasure (totalRate rate)).prod
    (Measure.infinitePi fun _ : ℕ => (markPMF rate hR).toMeasure)

instance [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    IsProbabilityMeasure (inputMeasure rate hR) := by
  have : IsProbabilityMeasure (expMeasure (totalRate rate)) :=
    isProbabilityMeasure_expMeasure (by exact_mod_cast hR)
  unfold inputMeasure
  infer_instance

/-- **Canonical interarrival coordinate.** The `n`-th real interarrival on the canonical input
space.

Source: introduced here as a coordinate projection. -/
def interarrival (n : ℕ) (ω : Input E) : ℝ := ω.1 n

/-- **Chronological marked stream.** Its `k`-th time is the sum of the first `k + 1`
interarrivals, totalized by `Real.toNNReal`, and its mark is the `k`-th categorical mark.

Source: introduced here from cumulative interarrival times and the corresponding marks. -/
noncomputable def eventStream (ω : Input E) : EventStream E := fun k =>
  (Real.toNNReal (PoissonProcess.arrivalTime interarrival (k + 1) ω), ω.2 k)

/-- **Event count of a finite marked stream.** The total number of events at or before `t`.

Source: introduced here for chronological marked streams. -/
noncomputable def eventCount (g : EventStream E) (t : ℝ≥0) : ℕ :=
  {k : ℕ | (g k).1 ≤ t}.ncard

/-- **Count of one mark in a finite marked event stream.**

Source: introduced here for chronological marked streams. -/
noncomputable def markedCount [DecidableEq E] (g : EventStream E) (e : E) (t : ℝ≥0) : ℕ :=
  {k : ℕ | (g k).1 ≤ t ∧ (g k).2 = e}.ncard

/-- **Measurability of the chronological stream map.** The map from canonical inputs to their
chronological marked stream is measurable.

Source: derived here from coordinatewise measurability. -/
theorem measurable_eventStream [MeasurableSpace E] [DiscreteMeasurableSpace E] :
    Measurable (eventStream : Input E → EventStream E) := by
  rw [measurable_pi_iff]
  intro k
  exact (measurable_real_toNNReal.comp
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i |>.comp measurable_fst)).prodMk
      (measurable_pi_apply k |>.comp measurable_snd)

/-- **Measurability of the event count.** The total event count at a fixed time is measurable as a
function of the stream.

Source: derived here from measurability of set cardinality. -/
theorem measurable_eventCount [MeasurableSpace E] (t : ℝ≥0) :
    Measurable (fun g : EventStream E => eventCount g t) := by
  have heval (k : ℕ) : Measurable (fun g : EventStream E => g k) := measurable_pi_apply k
  apply measurable_ncard.comp
  apply Measurable.of_mem
  intro k
  change Measurable fun g : EventStream E => (g k).1 ≤ t
  exact measurableSet_setOfPred.mp <|
    measurableSet_le (measurable_fst.comp (heval k)) measurable_const

/-- **Measurability of a marked count.** Counts of a fixed mark at a fixed time are measurable as
functions of the stream.

Source: derived here from measurability of set cardinality. -/
theorem measurable_markedCount [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E] (e : E) (t : ℝ≥0) :
    Measurable (fun g : EventStream E => markedCount g e t) := by
  have heval (k : ℕ) : Measurable (fun g : EventStream E => g k) := measurable_pi_apply k
  apply measurable_ncard.comp
  apply Measurable.of_mem
  intro k
  change Measurable fun g : EventStream E => (g k).1 ≤ t ∧ (g k).2 = e
  have heq' := (measurable_snd.comp (heval k)) (measurableSet_singleton e)
  change MeasurableSet {g : EventStream E | (g k).2 ∈ ({e} : Set E)} at heq'
  have heq : MeasurableSet {g : EventStream E | (g k).2 = e} := by
    simpa only [Set.mem_singleton_iff] using heq'
  exact measurableSet_setOfPred.mp <|
    (measurableSet_le (measurable_fst.comp (heval k)) measurable_const).inter heq

/-- **Mass of one marked-Poisson category.** The normalized categorical mark law assigns mass
`rate e / totalRate rate` to the mark `e`.

Source: derived here from `markPMF`. -/
theorem markPMF_toMeasure_real_singleton [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (rate : E → ℝ≥0) (hR : 0 < totalRate rate) (e : E) :
    (markPMF rate hR).toMeasure.real {e} = (rate e : ℝ) / totalRate rate := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton e)]
  change (ENNReal.ofReal ((rate e : ℝ) / totalRate rate)).toReal = _
  rw [ENNReal.toReal_ofReal]
  positivity

/-- **Interarrival marginal of the canonical input.** The first coordinate of the marked-Poisson
input has the infinite product law of rate-`totalRate rate` exponentials.

Source: derived here from the product construction of `inputMeasure`. -/
theorem measurePreserving_fst_inputMeasure [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    MeasurePreserving Prod.fst (inputMeasure rate hR)
      (Measure.infinitePi fun _ : ℕ => expMeasure (totalRate rate)) := by
  have : IsProbabilityMeasure (expMeasure (totalRate rate)) :=
    isProbabilityMeasure_expMeasure (by exact_mod_cast hR)
  simpa only [inputMeasure] using
    (measurePreserving_fst : MeasurePreserving Prod.fst
      ((Measure.infinitePi fun _ : ℕ => expMeasure (totalRate rate)).prod
        (Measure.infinitePi fun _ : ℕ => (markPMF rate hR).toMeasure))
      (Measure.infinitePi fun _ : ℕ => expMeasure (totalRate rate)))

/-- **Mark marginal of the canonical input.** The second coordinate of the marked-Poisson input
has the infinite product law of the categorical mark distribution.

Source: derived here from the product construction of `inputMeasure`. -/
theorem measurePreserving_snd_inputMeasure [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    MeasurePreserving Prod.snd (inputMeasure rate hR)
      (Measure.infinitePi fun _ : ℕ => (markPMF rate hR).toMeasure) := by
  have : IsProbabilityMeasure (expMeasure (totalRate rate)) :=
    isProbabilityMeasure_expMeasure (by exact_mod_cast hR)
  simpa only [inputMeasure] using
    (measurePreserving_snd : MeasurePreserving Prod.snd
      ((Measure.infinitePi fun _ : ℕ => expMeasure (totalRate rate)).prod
        (Measure.infinitePi fun _ : ℕ => (markPMF rate hR).toMeasure))
      (Measure.infinitePi fun _ : ℕ => (markPMF rate hR).toMeasure))

/-- **Exponential interarrival law.** Every canonical interarrival coordinate has exponential law
with the total channel rate.

Source: derived here from the product construction of `inputMeasure`. -/
theorem hasLaw_interarrival [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (rate : E → ℝ≥0) (hR : 0 < totalRate rate) (k : ℕ) :
    HasLaw (interarrival (E := E) k) (expMeasure (totalRate rate))
      (inputMeasure rate hR) := by
  let hExp : IsProbabilityMeasure (expMeasure (totalRate rate)) :=
    isProbabilityMeasure_expMeasure (by exact_mod_cast hR)
  let hExpAll : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (totalRate rate)) := fun _ => hExp
  change HasLaw (Function.eval k ∘ Prod.fst) (expMeasure (totalRate rate))
    (inputMeasure rate hR)
  exact ((measurePreserving_eval_infinitePi _ k).comp
    (measurePreserving_fst_inputMeasure rate hR)).hasLaw

/-- **Independent interarrivals.** The canonical interarrival coordinates are mutually independent.

Source: derived here from the product construction of `inputMeasure`. -/
theorem iIndepFun_interarrival [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    iIndepFun (interarrival (E := E)) (inputMeasure rate hR) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun k => by
    exact measurable_pi_apply k |>.comp measurable_fst]
  simp_rw [fun k => (hasLaw_interarrival rate hR k).map_eq]
  exact (measurePreserving_fst_inputMeasure rate hR).map_eq

/-- **Categorical mark law.** Every canonical mark coordinate has the normalized categorical law.

Source: derived here from the product construction of `inputMeasure`. -/
theorem hasLaw_mark [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (rate : E → ℝ≥0) (hR : 0 < totalRate rate) (k : ℕ) :
    HasLaw (fun ω : Input E => ω.2 k) (markPMF rate hR).toMeasure
      (inputMeasure rate hR) :=
  ((measurePreserving_eval_infinitePi _ k).comp
    (measurePreserving_snd_inputMeasure rate hR)).hasLaw

/-- **Independent marks.** The canonical categorical mark coordinates are mutually independent.

Source: derived here from the product construction of `inputMeasure`. -/
theorem iIndepFun_mark [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    iIndepFun (fun k (ω : Input E) => ω.2 k) (inputMeasure rate hR) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun k => by
    exact measurable_pi_apply k |>.comp measurable_snd]
  simp_rw [fun k => (hasLaw_mark rate hR k).map_eq]
  exact (measurePreserving_snd_inputMeasure rate hR).map_eq

/-- **Independence of times and marks.** The whole interarrival sequence and the whole mark sequence
are independent under the canonical input law.

Source: derived here from the product construction of `inputMeasure`. -/
theorem indepFun_interarrival_mark [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    IndepFun (fun ω : Input E => ω.1) (fun ω : Input E => ω.2) (inputMeasure rate hR) := by
  have : IsProbabilityMeasure (expMeasure (totalRate rate)) :=
    isProbabilityMeasure_expMeasure (by exact_mod_cast hR)
  simpa only [inputMeasure, id_eq] using
    (indepFun_prod (μ := Measure.infinitePi fun _ : ℕ => expMeasure (totalRate rate))
      (ν := Measure.infinitePi fun _ : ℕ => (markPMF rate hR).toMeasure)
      (X := fun x : ℕ → ℝ => x) (Y := fun x : ℕ → E => x) measurable_id measurable_id)

/-- **Total count of the canonical marked-Poisson process.**

Source: introduced here by counting the canonical exponential arrivals. -/
noncomputable def countingProcess (t : ℝ≥0) (ω : Input E) : ℕ :=
  PoissonProcess.count interarrival t ω

/-- **Poisson law of the total canonical count.** The total event count is a Poisson process whose
rate is the sum of the mark rates.

Source: derived here from the exponential-interarrival counting theorem. -/
theorem isPoissonProcess_countingProcess [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    IsPoissonProcess (countingProcess (E := E)) (totalRate rate) (inputMeasure rate hR) := by
  exact PoissonProcess.isPoissonProcess_count hR
    (hasLaw_interarrival rate hR) (iIndepFun_interarrival rate hR)

/-- **Regularity of the canonical event stream.** Almost surely its first time is positive, its
times are strictly increasing, and only finitely many events occur by each bounded time.

Source: derived here from positivity and divergence of exponential interarrivals. -/
theorem ae_eventStream_regular [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    ∀ᵐ ω ∂inputMeasure rate hR,
      0 < (eventStream ω 0).1 ∧ StrictMono (fun k => (eventStream ω k).1) ∧
        ∀ t : ℝ≥0, {k : ℕ | (eventStream ω k).1 ≤ t}.Finite := by
  filter_upwards
    [PoissonProcess.ae_interarrival_pos hR (hasLaw_interarrival rate hR),
      PoissonProcess.ae_arrivalTime_tendsto hR (hasLaw_interarrival rate hR)
        (iIndepFun_interarrival rate hR)] with ω hpos htend
  have harr_pos (k : ℕ) : 0 < PoissonProcess.arrivalTime interarrival (k + 1) ω := by
    rw [PoissonProcess.arrivalTime]
    exact lt_of_lt_of_le (hpos 0)
      (Finset.single_le_sum (fun i _ => (hpos i).le) (by simp))
  refine ⟨by simpa [eventStream, PoissonProcess.arrivalTime] using hpos 0, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro k
    simp only [eventStream]
    rw [Real.toNNReal_lt_toNNReal_iff (harr_pos (k + 1))]
    simp only [PoissonProcess.arrivalTime, Finset.sum_range_succ]
    exact lt_add_of_pos_right _ (hpos (k + 1))
  · intro t
    have heq : {k : ℕ | (eventStream ω k).1 ≤ t} =
        {k : ℕ | PoissonProcess.arrivalTime interarrival (k + 1) ω ≤ t} := by
      ext k
      simp only [Set.mem_ofPred_eq, eventStream]
      exact Real.toNNReal_le_iff_le_coe
    rw [heq]
    exact PoissonProcess.finite_arrivals htend t

/-- **Law of the canonical finite marked-Poisson event stream.**

Source: introduced here as the pushforward of `inputMeasure` by `eventStream`. -/
noncomputable def eventStreamMeasure [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [DiscreteMeasurableSpace E]
    (rate : E → ℝ≥0) (hR : 0 < totalRate rate) : Measure (EventStream E) :=
  (inputMeasure rate hR).map eventStream

instance [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    [DiscreteMeasurableSpace E] (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    IsProbabilityMeasure (eventStreamMeasure rate hR) := by
  unfold eventStreamMeasure
  infer_instance

private theorem measurableSet_strictMono_times [MeasurableSpace E] :
    MeasurableSet {g : EventStream E | StrictMono fun k => (g k).1} := by
  rw [show {g : EventStream E | StrictMono fun k => (g k).1} =
      ⋂ k : ℕ, {g | (g k).1 < (g (k + 1)).1} by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h k => h (Nat.lt_succ_self k), strictMono_nat_of_lt_succ⟩]
  exact MeasurableSet.iInter fun k => measurableSet_lt
    (measurable_fst.comp (measurable_pi_apply k))
    (measurable_fst.comp (measurable_pi_apply (k + 1)))

private theorem measurableSet_locallyFinite_times [MeasurableSpace E] :
    MeasurableSet {g : EventStream E | ∀ t : ℝ≥0, {k : ℕ | (g k).1 ≤ t}.Finite} := by
  rw [show {g : EventStream E | ∀ t : ℝ≥0, {k : ℕ | (g k).1 ≤ t}.Finite} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋂ k : ℕ, {g | k < m ∨ (n : ℝ≥0) < (g k).1} by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h n
      let s : Finset ℕ := (h (n : ℝ≥0)).toFinset
      refine ⟨s.sup id + 1, fun k => ?_⟩
      by_cases hk : k < s.sup id + 1
      · exact Or.inl hk
      · refine Or.inr (lt_of_not_ge fun htime => hk ?_)
        have hkfin : k ∈ s := by
          simp only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact htime
        have hle : k ≤ s.sup id := Finset.le_sup (f := id) hkfin
        omega
    · intro h t
      obtain ⟨n : ℕ, hn : t ≤ n⟩ := exists_nat_ge t
      obtain ⟨m, hm⟩ := h n
      exact (Set.finite_Iio m).subset fun k hk => by
        rcases hm k with hkm | htime
        · exact hkm
        · exact False.elim ((not_lt_of_ge (hk.trans hn)) htime)]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro m
  apply MeasurableSet.iInter
  intro k
  by_cases hkm : k < m
  · simp [hkm]
  · simpa [hkm] using measurableSet_lt measurable_const
      (measurable_fst.comp (measurable_pi_apply k :
        Measurable fun g : EventStream E => g k))

private theorem measurableSet_eventStream_regular [MeasurableSpace E] :
    MeasurableSet {g : EventStream E |
      0 < (g 0).1 ∧ StrictMono (fun k => (g k).1) ∧
        ∀ t : ℝ≥0, {k : ℕ | (g k).1 ≤ t}.Finite} :=
  (measurableSet_lt measurable_const
    (measurable_fst.comp (measurable_pi_apply 0))).inter
      (measurableSet_strictMono_times.inter measurableSet_locallyFinite_times)

/-- **Regularity under the event-stream law.** Almost every stream has strictly increasing positive
times and is locally finite.

Source: derived here from `ae_eventStream_regular`. -/
theorem ae_eventStreamMeasure_regular [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [DiscreteMeasurableSpace E]
    (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    ∀ᵐ g ∂eventStreamMeasure rate hR,
      0 < (g 0).1 ∧ StrictMono (fun k => (g k).1) ∧
        ∀ t : ℝ≥0, {k : ℕ | (g k).1 ≤ t}.Finite := by
  rw [eventStreamMeasure,
    ae_map_iff measurable_eventStream.aemeasurable measurableSet_eventStream_regular]
  exact ae_eventStream_regular rate hR

/-- **Canonical event-count identity.** The total event count of the canonical stream equals its
exponential-arrival count.

Source: derived here from the definitions of `eventStream` and `countingProcess`. -/
theorem eventCount_eventStream (ω : Input E) (t : ℝ≥0) :
    eventCount (eventStream ω) t = countingProcess t ω := by
  unfold eventCount eventStream countingProcess PoissonProcess.count
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, Real.toNNReal_le_iff_le_coe]

private theorem arrivedSet_eq_Iio_count {T : ℕ → Ω → ℝ} {ω : Ω}
    (hpos : ∀ i, 0 < T i ω)
    (htend : Filter.Tendsto (fun n => PoissonProcess.arrivalTime T n ω)
      Filter.atTop Filter.atTop) (t : ℝ≥0) :
    {n : ℕ | PoissonProcess.arrivalTime T (n + 1) ω ≤ t} =
      Set.Iio (PoissonProcess.count T t ω) := by
  let K := PoissonProcess.count T t ω
  have hgap := (PoissonProcess.count_eq_iff hpos htend t K).mp rfl
  have hmono := PoissonProcess.arrivalTime_mono T ω (fun i => (hpos i).le)
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_Iio]
  constructor
  · intro hn
    by_contra hnot
    have hle := hmono (show K + 1 ≤ n + 1 by omega)
    linarith [hgap.2]
  · intro hn
    exact (hmono (show n + 1 ≤ K by omega)).trans hgap.1

/-- **Channel counts as finite markings.** On every regular canonical input, counting events
with a fixed mark agrees with finite marking of the total Poisson count.

Source: derived here from the definitions of `eventStream`, `markedCount`, and finite marking. -/
theorem markedCount_eventStream [DecidableEq E] (ω : Input E)
    (hpos : ∀ i, 0 < interarrival i ω)
    (htend : Filter.Tendsto (fun n => PoissonProcess.arrivalTime interarrival n ω)
      Filter.atTop Filter.atTop) (e : E) (t : ℝ≥0) :
    markedCount (eventStream ω) e t =
      PoissonProcess.markedCount (countingProcess (E := E)) (fun i ω => ω.2 i) e t ω := by
  unfold markedCount eventStream PoissonProcess.markedCount PoissonProcess.thinning countingProcess
  simp only [decide_eq_true_eq]
  rw [show {k : ℕ | Real.toNNReal (PoissonProcess.arrivalTime interarrival (k + 1) ω) ≤ t ∧
      ω.2 k = e} =
      {k : ℕ | PoissonProcess.arrivalTime interarrival (k + 1) ω ≤ t ∧ ω.2 k = e} by
    ext k
    simp only [Set.mem_ofPred_eq, Real.toNNReal_le_iff_le_coe]]
  rw [show {k : ℕ | PoissonProcess.arrivalTime interarrival (k + 1) ω ≤ t ∧ ω.2 k = e} =
      Set.Iio (PoissonProcess.count interarrival t ω) ∩ {k | ω.2 k = e} by
    rw [← arrivedSet_eq_Iio_count hpos htend t]
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]]
  rw [← Set.ncard_coe_finset]
  congr 1
  ext k
  simp

private theorem indepFun_countingProcess_mark [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    IndepFun (fun ω t => countingProcess t ω) (fun ω i => ω.2 i) (inputMeasure rate hR) := by
  have hcount : Measurable fun x : ℕ → ℝ => fun t : ℝ≥0 =>
      PoissonProcess.count (fun i x => x i) t x := by
    exact PoissonProcess.measurable_count fun i => measurable_pi_apply i
  have h := (indepFun_interarrival_mark rate hR).comp hcount measurable_id
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_) .rfl
  funext t
  rfl

/-- **Finite marked channel processes on the canonical input.** Every marked count is a Poisson
process at its unnormalized rate, and the whole marked counting paths are mutually independent.

Source: derived here from joint finite marking and the normalized categorical law. -/
theorem markedCount_input_processes [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    (∀ e, IsPoissonProcess
      (PoissonProcess.markedCount (countingProcess (E := E)) (fun i ω => ω.2 i) e)
      (rate e) (inputMeasure rate hR)) ∧
    iIndepFun (fun e ω t =>
      PoissonProcess.markedCount (countingProcess (E := E)) (fun i ω => ω.2 i) e t ω)
      (inputMeasure rate hR) := by
  have h := (isPoissonProcess_countingProcess rate hR).markedCount
    (ν := (markPMF rate hR).toMeasure) (hasLaw_mark rate hR)
      (iIndepFun_mark rate hR) (indepFun_countingProcess_mark rate hR)
  have hprob (e : E) : ((markPMF rate hR).toMeasure.real {e}).toNNReal =
      rate e / totalRate rate := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_div,
      markPMF_toMeasure_real_singleton rate hR e]
  have hrate (e : E) : totalRate rate * ((markPMF rate hR).toMeasure.real {e}).toNNReal =
      rate e := by
    rw [hprob, mul_comm, div_mul_cancel₀ _ hR.ne']
  constructor
  · intro e
    simpa only [hrate] using h.1 e
  · exact h.2

/-- **Almost-sure equality of canonical and chronological marked counts.**

Source: derived here from `markedCount_eventStream` and regularity of exponential arrivals. -/
theorem ae_markedCount_eventStream [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    ∀ᵐ ω ∂inputMeasure rate hR, ∀ e t,
      markedCount (eventStream ω) e t =
        PoissonProcess.markedCount (countingProcess (E := E)) (fun i ω => ω.2 i) e t ω := by
  filter_upwards
    [PoissonProcess.ae_interarrival_pos hR (hasLaw_interarrival rate hR),
      PoissonProcess.ae_arrivalTime_tendsto hR (hasLaw_interarrival rate hR)
        (iIndepFun_interarrival rate hR)] with ω hpos htend
  exact fun e t => markedCount_eventStream ω hpos htend e t

/-- **Transition probabilities of normalized finite marks.** The one-mark transition entry is the
sum of normalized rates of marks that produce the target state.

Source: derived here from `markPMF` and finite additivity. -/
theorem markTransition_markPMF_apply {S : Type*} [Fintype E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [DiscreteMeasurableSpace E]
    [DecidableEq S] (rate : E → ℝ≥0) (hR : 0 < totalRate rate) (f : S → E → S)
    (x y : S) :
    IteratedRandomMap.markTransition (markPMF rate hR).toMeasure f x y =
      ∑ e, if f x e = y then (rate e : ℝ) / totalRate rate else 0 := by
  classical
  rw [IteratedRandomMap.markTransition_apply]
  have hset : {e : E | f x e = y} =
      (↑(Finset.univ.filter fun e => f x e = y) : Set E) := by
    ext e
    simp
  rw [hset, ← sum_measureReal_singleton]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs
  · exact markPMF_toMeasure_real_singleton rate hR e
  · rfl

/-- **Uniformized generator of normalized finite marks.** Scaling the one-mark transition minus the
identity by the total rate gives the sum of the individual marked update generators.

Source: derived here from `markTransition_markPMF_apply`. -/
theorem smul_markTransition_sub_one_apply {S : Type*} [Fintype E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [DiscreteMeasurableSpace E]
    [DecidableEq S] (rate : E → ℝ≥0) (hR : 0 < totalRate rate)
    (f : S → E → S) (x y : S) :
    (((totalRate rate : ℝ) •
      (IteratedRandomMap.markTransition (markPMF rate hR).toMeasure f - 1)) x y) =
      ∑ e, (rate e : ℝ) *
        ((if f x e = y then 1 else 0) - (if x = y then 1 else 0)) := by
  classical
  have hP := markTransition_markPMF_apply rate hR f x y
  have hsum : ∑ e, (rate e : ℝ) = (totalRate rate : ℝ) := by
    simp [totalRate]
  have hcancel (e : E) : (totalRate rate : ℝ) *
      ((rate e : ℝ) / totalRate rate) = rate e := by
    field_simp
  rw [Matrix.smul_apply, Matrix.sub_apply, hP, Matrix.one_apply]
  simp only [smul_eq_mul]
  rw [mul_sub, mul_sum]
  simp_rw [mul_ite, hcancel, mul_zero]
  by_cases hxy : x = y
  · subst y
    simp only [ite_true, mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero]
    rw [hsum]
  · simp [hxy]

/-- **Measurability of a finite-state marked-stream reading.** Applying the first `eventCount g t`
marks of a measurable finite-state update is measurable in the chronological stream `g`.

Source: derived here from measurability of finite iteration and event counts. -/
theorem measurable_run_eventCount [MeasurableSpace E] [MeasurableSingletonClass E]
    {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (f : S → E → S) (hf : Measurable fun p : S × E => f p.1 p.2) (x : S) (t : ℝ≥0) :
    Measurable fun g : EventStream E =>
      IteratedRandomMap.run f x (fun k => (g k).2) (eventCount g t) := by
  let marks : EventStream E → ℕ → E := fun g k => (g k).2
  have hm : Measurable marks :=
    Measurable.of_eval fun k => measurable_snd.comp (measurable_pi_apply k)
  have hrun : Measurable fun p : ℕ × EventStream E =>
      IteratedRandomMap.run f x (marks p.2) p.1 :=
    measurable_from_prod_countable_right fun k =>
      (IteratedRandomMap.measurable_run hf x k).comp hm
  exact hrun.comp ((measurable_eventCount t).prodMk measurable_id)

/-- **Finite-dimensional laws of a chronological marked stream.** Reading a measurable update from
the rate-normalized chronological stream gives the matrix-exponential finite-dimensional laws of
its uniformized generator, including at repeated observation times.

Source: derived here from `IteratedRandomMap.measureReal_run_poisson_fdd`. -/
theorem eventStreamMeasure_run_fdd [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [DiscreteMeasurableSpace E]
    {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [DiscreteMeasurableSpace S]
    (rate : E → ℝ≥0) (hR : 0 < totalRate rate) (f : S → E → S)
    (hf : Measurable fun p : S × E => f p.1 p.2) (x : S) {n : ℕ}
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) (y : Fin (n + 1) → S) :
    eventStreamMeasure rate hR {g |
      ∀ i, IteratedRandomMap.run f x (fun k => (g k).2) (eventCount g (t i)) = y i} =
      ENNReal.ofReal
        (ctmcTransition
            ((totalRate rate : ℝ) •
              (IteratedRandomMap.markTransition (markPMF rate hR).toMeasure f - 1))
            (↑(t 0) : ℝ) x (y 0) *
          ∏ i : Fin n,
            ctmcTransition
                ((totalRate rate : ℝ) •
                  (IteratedRandomMap.markTransition (markPMF rate hR).toMeasure f - 1))
              (↑(t i.succ - t i.castSucc) : ℝ) (y i.castSucc) (y i.succ)) := by
  classical
  let q : Fin (n + 2) → ℝ≥0 := Fin.cases 0 t
  let j : Fin (n + 2) → S := Fin.cases x y
  have hq0 : q 0 = 0 := rfl
  have hq : Monotone q := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    refine Fin.cases (by simp [q]) (fun k => ?_) i
    simpa [q] using ht k.castSucc_le_succ
  have hfd := IteratedRandomMap.measureReal_run_poisson_fdd
    (markPMF rate hR).toMeasure hf (hasLaw_mark rate hR) (iIndepFun_mark rate hR)
      (isPoissonProcess_countingProcess rate hR) (indepFun_countingProcess_mark rate hR)
      q hq0 hq j
  let A : Set (EventStream E) := {g |
    ∀ i, IteratedRandomMap.run f x (fun k => (g k).2) (eventCount g (t i)) = y i}
  have hA : MeasurableSet A := by
    change MeasurableSet {g : EventStream E |
      ∀ i, IteratedRandomMap.run f x (fun k => (g k).2) (eventCount g (t i)) = y i}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun (measurable_run_eventCount f hf x (t i)) measurable_const
  have hpre : eventStream ⁻¹' A = {ω : Input E |
      ∀ i, IteratedRandomMap.run f x (fun k => ω.2 k) (countingProcess (t i) ω) = y i} := by
    ext ω
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, eventStream]
    simp_rw [eventCount_eventStream]
  change eventStreamMeasure rate hR A = _
  rw [eventStreamMeasure, Measure.map_apply measurable_eventStream hA, hpre,
    ← ENNReal.ofReal_toReal (measure_ne_top (inputMeasure rate hR) _)]
  congr 1
  change (inputMeasure rate hR).real {ω : Input E |
    ∀ i, IteratedRandomMap.run f x (fun k => ω.2 k) (countingProcess (t i) ω) = y i} = _
  rw [Fin.prod_univ_succ] at hfd
  have hq_one : q (0 : Fin (n + 1)).succ = t 0 := rfl
  have hj_one : j (0 : Fin (n + 1)).succ = y 0 := rfl
  rw [hq_one, hj_one] at hfd
  simpa [q, j] using hfd

private theorem iIndepFun_map_of_comp {A B I V : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace V] [Finite I] {μ : Measure A}
    [IsProbabilityMeasure μ] {X : I → B → V} {f : A → B} (hf : Measurable f)
    (hX : ∀ i, Measurable (X i)) (h : iIndepFun (fun i a => X i (f a)) μ) :
    iIndepFun X (μ.map f) := by
  let _ : Fintype I := Fintype.ofFinite I
  apply (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).2
  rw [Measure.map_map (Measurable.of_eval hX) hf]
  change μ.map (fun a i => X i (f a)) = Measure.pi fun i => (μ.map f).map (X i)
  calc
    _ = Measure.pi (fun i => μ.map (fun a => X i (f a))) :=
      h.map_fun_eq_pi_map (fun i => ((hX i).comp hf).aemeasurable)
    _ = _ := by
      congr 1
      funext i
      rw [Measure.map_map (hX i) hf]
      change μ.map (fun a => X i (f a)) = μ.map (fun a => X i (f a))
      rfl

private theorem hasLaw_map_of_comp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μ : Measure A} {ν : Measure C} {X : B → C} {f : A → B}
    (hf : Measurable f) (hX : Measurable X) (h : HasLaw (fun a => X (f a)) ν μ) :
    HasLaw X ν (μ.map f) := by
  refine ⟨hX.aemeasurable, ?_⟩
  rw [Measure.map_map hX hf]
  change μ.map (fun a => X (f a)) = ν
  exact h.map_eq

/-- **Poisson channels of the chronological marked stream.** Under the canonical chronological
stream law, the marked counting paths are mutually independent; every channel has independent
increments with its prescribed Poisson law.

Source: derived here from finite Poisson marking and the chronological stream map. -/
theorem eventStream_markedCount_processes [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [DiscreteMeasurableSpace E]
    (rate : E → ℝ≥0) (hR : 0 < totalRate rate) :
    iIndepFun (fun e g t => markedCount g e t) (eventStreamMeasure rate hR) ∧
      ∀ e,
        HasIndepIncrements (fun t g => markedCount g e t) (eventStreamMeasure rate hR) ∧
        ∀ a b : ℝ≥0, a ≤ b →
          HasLaw (fun g => markedCount g e b - markedCount g e a)
            (poissonMeasure (rate e * (b - a))) (eventStreamMeasure rate hR) := by
  let C (e : E) (g : EventStream E) (t : ℝ≥0) := markedCount g e t
  have hproc := markedCount_input_processes rate hR
  have heq (e : E) :
      (fun ω t => PoissonProcess.markedCount (countingProcess (E := E))
        (fun i ω => ω.2 i) e t ω) =ᵐ[inputMeasure rate hR]
        fun ω => C e (eventStream ω) := by
    filter_upwards [ae_markedCount_eventStream rate hR] with ω hω
    funext t
    exact (hω e t).symm
  have hmC (e : E) : Measurable (C e) :=
    Measurable.of_eval fun t => measurable_markedCount e t
  have hindInput : iIndepFun (fun e ω => C e (eventStream ω)) (inputMeasure rate hR) := by
    exact hproc.2.congr heq
  refine ⟨iIndepFun_map_of_comp measurable_eventStream hmC hindInput, ?_⟩
  intro e
  constructor
  · intro n t ht
    have hi := (hproc.1 e).hasIndepIncrements n t ht
    have hi' : iIndepFun (fun (i : Fin n) ω =>
        C e (eventStream ω) (t i.succ) - C e (eventStream ω) (t i.castSucc))
        (inputMeasure rate hR) := by
      apply hi.congr
      intro i
      filter_upwards [heq e] with ω hω
      rw [congrFun hω (t i.succ), congrFun hω (t i.castSucc)]
    have hmIncr (i : Fin n) : Measurable (fun g : EventStream E =>
        C e g (t i.succ) - C e g (t i.castSucc)) :=
      (Measurable.of_discrete (f := fun p : ℕ × ℕ => p.1 - p.2)).comp
        ((measurable_markedCount e (t i.succ)).prodMk
          (measurable_markedCount e (t i.castSucc)))
    change iIndepFun (fun (i : Fin n) g =>
      C e g (t i.succ) - C e g (t i.castSucc)) (eventStreamMeasure rate hR)
    rw [eventStreamMeasure]
    exact iIndepFun_map_of_comp measurable_eventStream hmIncr hi'
  · intro a b hab
    have hl := (hproc.1 e).hasLaw_sub hab
    have hl' : HasLaw (fun ω => C e (eventStream ω) b - C e (eventStream ω) a)
        (poissonMeasure (rate e * (b - a))) (inputMeasure rate hR) := by
      apply hl.congr
      filter_upwards [heq e] with ω hω
      rw [congrFun hω b, congrFun hω a]
    have hmSub : Measurable (fun g : EventStream E => C e g b - C e g a) :=
      (Measurable.of_discrete (f := fun p : ℕ × ℕ => p.1 - p.2)).comp
        ((measurable_markedCount e b).prodMk (measurable_markedCount e a))
    change HasLaw (fun g => C e g b - C e g a)
      (poissonMeasure (rate e * (b - a))) (eventStreamMeasure rate hR)
    rw [eventStreamMeasure]
    exact hasLaw_map_of_comp measurable_eventStream hmSub hl'

end ProbabilityTheory.MarkedPoissonProcess
