/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.HazardTimeChange
public import MathlibExt.Probability.Distributions.ListSelection
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Marked point processes with history-dependent rates, and their likelihood

A process moves through states `x : X`. In state `x`, an event of mark `y : Y` (a finite type)
occurs at rate `rate x t y` at time `t`, and the state then becomes `next x y`. This file builds
the process sequentially from i.i.d. inputs and computes the probability density of its events.

**Construction.** Each step uses a unit exponential clock `E` and an independent uniform `V` on
`(0, 1]` (`stepLaw`; the inputs form the i.i.d. sequence `inputMeasure`). From state `x` at time
`τ`, the next event happens at the waiting time with the total rate
`totalRate x t = ∑_y rate x t y` (`hazardTime`, the time change of `E` by the cumulative total
rate), and its mark is drawn from the weights `rate x t y / totalRate x t` at that time with
`V` (`finSelect`). The process stops, with event time `⊤`, when the next event never happens
(`event`). This is the jump chain / holding time construction of a time-inhomogeneous jump
process, with holding times of time-varying rate.

**Likelihood.** For nonnegative rates, measurable in time, with locally integrable total rates,
and a starting time `τ ≥ 0`, the probability that exactly `K` events happen, with marks
`y₀, …, y_{K-1}` and times in a measurable set `B`, is `∫_B density x τ y t dt`
(`measure_eventSet`). Here `density` is the product of the successive event densities
`rate x_k t_k y_k exp (-∫_{t_{k-1}}^{t_k} totalRate x_k)` (on `t_{k-1} < t_k`, with `t_{-1} = τ`
and `x_k` the state after `k` events) and of the probability
`exp (-∫_{t_{K-1}}^∞ totalRate x_K)` that no further event happens. In closed form
(`density_eq`) this is Jacod's formula

`1{τ < t₀ < ⋯ < t_{K-1}} exp (-∫_τ^∞ totalRate (x(u)) u du) ∏_k rate x_k t_k y_k`,

where `x(u)` is the state just before time `u`. Exponentials of infinite integrals are `0`
(`EReal.exp`).

## Main definitions

* `HazardProcess.totalRate`, `HazardProcess.stepLaw`, `HazardProcess.inputMeasure`.
* `HazardProcess.event rate next k x τ ω`: the time and mark of the `k`-th event (from `0`).
* `HazardProcess.eventSet rate next x τ K y B`: exactly `K` events, with marks `y` and times in
  `B`.
* `HazardProcess.density`, `HazardProcess.stateBefore`, `HazardProcess.stateAt`.

## Main results

* `HazardProcess.measure_eventSet`: the probability of `eventSet` is the integral of `density`.
* `HazardProcess.density_eq`: Jacod's closed form of the density.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253.
* P. K. Andersen, Ø. Borgan, R. D. Gill and N. Keiding, *Statistical Models Based on Counting
  Processes*, Springer (1993).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace ProbabilityTheory

namespace HazardProcess

variable {X Y : Type*} [Fintype Y] [Nonempty Y]

section Defs

variable (rate : X → ℝ → Y → ℝ) (next : X → Y → X)

/-- The total rate `∑_y rate x t y` of events in state `x` at time `t`. -/
def totalRate (x : X) (t : ℝ) : ℝ := ∑ y, rate x t y

/-- The weight `rate x t y / totalRate x t` of the mark `y` for an event in state `x` at time
`t`; all weights are `0` when the total rate is `0`. -/
def markWeight (x : X) (t : ℝ) (y : Y) : ℝ := rate x t y / totalRate rate x t

/-- The law of the inputs of one step: a unit exponential clock and an independent uniform
variable on `(0, 1]`. -/
def stepLaw : Measure (ℝ × ℝ) := (expMeasure 1).prod (volume.restrict (Ioc 0 1))

/-- The law of the i.i.d. sequence of step inputs. -/
def inputMeasure : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ => stepLaw

/-- The time of the next event from state `x` at time `τ`, driven by the step input `z`: the
waiting time with the total rate of `x` after `τ` (`⊤` if it never comes, and `⊤` after a
stopped process, `τ = ⊤`). -/
def eventTime (x : X) (τ : ℝ≥0∞) (z : ℝ × ℝ) : ℝ≥0∞ :=
  if τ = ⊤ then ⊤ else hazardTime (totalRate rate x) τ.toReal z.1

/-- The mark of the next event from state `x` at time `τ`, drawn with the uniform part of `z`
from the mark weights at the event time. -/
def eventMark (x : X) (τ : ℝ≥0∞) (z : ℝ × ℝ) : Y :=
  finSelect (Classical.arbitrary Y) (markWeight rate x (eventTime rate x τ z).toReal) z.2

/-- The time and mark of the `k`-th event (counting from `0`) of the process started in state
`x` at time `τ`, driven by the inputs `ω`. Its time is `⊤` once the process has stopped. -/
def event : ℕ → X → ℝ≥0∞ → (ℕ → ℝ × ℝ) → ℝ≥0∞ × Y
  | 0, x, τ, ω => (eventTime rate x τ (ω 0), eventMark rate x τ (ω 0))
  | k + 1, x, τ, ω =>
    event k (next x (eventMark rate x τ (ω 0))) (eventTime rate x τ (ω 0)) fun i => ω (i + 1)

/-- The inputs for which the process started in state `x` at time `τ` has exactly `K` events,
with marks `y` and times in `B`. -/
def eventSet (x : X) (τ : ℝ≥0∞) (K : ℕ) (y : Fin K → Y) (B : Set (Fin K → ℝ)) :
    Set (ℕ → ℝ × ℝ) :=
  {ω | (∀ i : Fin K, (event rate next i x τ ω).1 ≠ ⊤ ∧ (event rate next i x τ ω).2 = y i) ∧
    (fun i : Fin K => (event rate next i x τ ω).1.toReal) ∈ B ∧
    (event rate next K x τ ω).1 = ⊤}

/-- The density of exactly `K` events with marks `y` at times `t`, for the process started in
state `x` at time `τ` (under the hypotheses of `measure_eventSet`): the density
`rate x t₀ y₀ exp (-∫_τ^{t₀} totalRate x)` of the first event (on `t₀ > τ`) times the density of
the remaining events from `next x y₀` at time `t₀`, and for `K = 0` the probability
`exp (-∫_τ^∞ totalRate x)` that no event happens. -/
def density : (K : ℕ) → X → ℝ → (Fin K → Y) → (Fin K → ℝ) → ℝ≥0∞
  | 0, x, τ, _, _ =>
    EReal.exp (-((∫⁻ u in Ioi τ, ENNReal.ofReal (totalRate rate x u) : ℝ≥0∞) : EReal))
  | K + 1, x, τ, y, t =>
    (Ioi τ).indicator (fun s => ENNReal.ofReal
      (rate x s (y 0) * Real.exp (-∫ u in τ..s, totalRate rate x u))) (t 0) *
      density K (next x (y 0)) (t 0) (Fin.tail y) (Fin.tail t)

/-- The state just before time `u` when the events have marks `y` and times `t` (in increasing
order), starting from `x`: apply `next` along the events that happen before `u`. -/
def stateBefore : (K : ℕ) → X → (Fin K → Y) → (Fin K → ℝ) → ℝ → X
  | 0, x, _, _, _ => x
  | K + 1, x, y, t, u =>
    if t 0 < u then stateBefore K (next x (y 0)) (Fin.tail y) (Fin.tail t) u else x

/-- The state just before the `i`-th event when the events have marks `y`, starting from `x`. -/
def stateAt : (K : ℕ) → X → (Fin K → Y) → Fin K → X
  | 0, _, _, i => i.elim0
  | K + 1, x, y, i => Fin.cases x (fun j => stateAt K (next x (y 0)) (Fin.tail y) j) i

end Defs

instance : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioc]⟩

instance : IsProbabilityMeasure stepLaw := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  unfold stepLaw
  infer_instance

instance : IsProbabilityMeasure inputMeasure := by
  unfold inputMeasure
  infer_instance

/-! ### Splitting off the first step -/

/-- The sequence with head `z` and tail `ω`. -/
private def seqCons {α : Type*} (z : α) (ω : ℕ → α) : ℕ → α
  | 0 => z
  | n + 1 => ω n

private lemma measurable_seqCons {α : Type*} [MeasurableSpace α] :
    Measurable fun p : α × (ℕ → α) => seqCons p.1 p.2 := by
  refine Measurable.of_eval fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

/-- Under an i.i.d. product law, the head and the tail are independent, with laws the step law
and the law of the whole sequence. -/
private lemma infinitePi_map_head_tail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun f => (f 0, fun i => f (i + 1))) =
      μ.prod (Measure.infinitePi fun _ : ℕ => μ) := by
  set P := Measure.infinitePi fun _ : ℕ => μ
  have htail : Measurable fun f : ℕ → α => fun i => f (i + 1) :=
    Measurable.of_eval fun i => measurable_pi_apply (i + 1)
  have hind : IndepFun (fun f : ℕ → α => f 0) (fun f => fun i => f (i + 1)) P := by
    have h := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ x => x)
      (fun _ => measurable_id)
    rw [iIndepFun_iff_iIndep] at h
    have hI := indep_iSup_of_disjoint (fun k => (measurable_pi_apply k).comap_le) h
      (S := Set.Iio 1) (T := Set.Ici 1)
      (Set.disjoint_left.mpr fun k hk hk' => absurd (Set.mem_Iio.mp hk) (not_lt.mpr hk'))
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_) ?_
    · exact le_iSup₂ (f := fun k (_ : k ∈ Set.Iio 1) =>
        MeasurableSpace.comap (fun f : ℕ → α => f k) inferInstance) 0
        (Set.mem_Iio.mpr Nat.zero_lt_one)
    · rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.pi]
      refine iSup_le fun j => ?_
      rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
      exact le_iSup₂ (f := fun k (_ : k ∈ Set.Ici 1) =>
        MeasurableSpace.comap (fun f : ℕ → α => f k) inferInstance) (j + 1)
        (Set.mem_Ici.mpr (Nat.le_add_left 1 j))
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    htail.aemeasurable).1 hind]
  congr 1
  · exact Measure.infinitePi_map_eval _ 0
  · exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ)
      (f := fun j => j + 1) (add_left_injective 1)

/-- The probability of a measurable set of input sequences, conditioned on the first step. -/
private lemma inputMeasure_eq_lintegral {S : Set (ℕ → ℝ × ℝ)} (hS : MeasurableSet S) :
    inputMeasure S = ∫⁻ z, inputMeasure {ω | seqCons z ω ∈ S} ∂stepLaw := by
  have hS' : MeasurableSet {p : (ℝ × ℝ) × (ℕ → ℝ × ℝ) | seqCons p.1 p.2 ∈ S} :=
    measurable_seqCons hS
  have hpre : S = (fun f : ℕ → ℝ × ℝ => (f 0, fun i => f (i + 1))) ⁻¹'
      {p | seqCons p.1 p.2 ∈ S} := by
    ext f
    simp only [mem_preimage, mem_ofPred_eq]
    have : seqCons (f 0) (fun i => f (i + 1)) = f := by
      funext n; cases n <;> rfl
    rw [this]
  have hmeas : Measurable fun f : ℕ → ℝ × ℝ => (f 0, fun i => f (i + 1)) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun i => measurable_pi_apply (i + 1))
  conv_lhs => rw [hpre]
  rw [← Measure.map_apply hmeas hS', inputMeasure, infinitePi_map_head_tail,
    Measure.prod_apply hS']
  rfl

/-! ### Measurability -/

section Measurability

variable {rate : X → ℝ → Y → ℝ} {next : X → Y → X}

omit [Nonempty Y] in
lemma totalRate_nonneg (hr0 : ∀ x t y, 0 ≤ rate x t y) (x : X) (t : ℝ) :
    0 ≤ totalRate rate x t :=
  Finset.sum_nonneg fun y _ => hr0 x t y

omit [Nonempty Y] in
lemma measurable_totalRate (hrm : ∀ x y, Measurable fun t => rate x t y) (x : X) :
    Measurable (totalRate rate x) := by
  unfold totalRate
  exact Finset.measurable_fun_sum _ fun y _ => hrm x y

omit [Nonempty Y] in
lemma measurable_markWeight (hrm : ∀ x y, Measurable fun t => rate x t y) (x : X) (y : Y) :
    Measurable fun t => markWeight rate x t y :=
  (hrm x y).div (measurable_totalRate hrm x)

omit [Nonempty Y] in
lemma measurable_eventTime (hr0 : ∀ x t y, 0 ≤ rate x t y)
    (hri : ∀ x, LocallyIntegrable (totalRate rate x) volume) (x : X) :
    Measurable fun p : ℝ≥0∞ × (ℝ × ℝ) => eventTime rate x p.1 p.2 := by
  unfold eventTime
  exact Measurable.ite ((measurableSet_singleton ⊤).preimage measurable_fst) measurable_const
    ((measurable_hazardTime (totalRate_nonneg hr0 x) (hri x)).comp
      (measurable_fst.ennreal_toReal.prodMk measurable_snd.fst))

variable [MeasurableSpace Y]

lemma measurable_eventMark (hr0 : ∀ x t y, 0 ≤ rate x t y)
    (hrm : ∀ x y, Measurable fun t => rate x t y)
    (hri : ∀ x, LocallyIntegrable (totalRate rate x) volume) (x : X) :
    Measurable fun p : ℝ≥0∞ × (ℝ × ℝ) => eventMark rate x p.1 p.2 := by
  have h := measurable_listSelect (d := Classical.arbitrary Y) (α := ℝ≥0∞ × (ℝ × ℝ))
    (q := fun p => markWeight rate x (eventTime rate x p.1 p.2).toReal)
    (fun y => (measurable_markWeight hrm x y).comp
      (measurable_eventTime hr0 hri x).ennreal_toReal) (Finset.univ : Finset Y).toList
  exact h.comp (measurable_id.prodMk measurable_snd.snd)

variable [MeasurableSingletonClass Y]

/- Each event is jointly measurable in the starting time and the inputs. -/
theorem measurable_event (hr0 : ∀ x t y, 0 ≤ rate x t y)
    (hrm : ∀ x y, Measurable fun t => rate x t y)
    (hri : ∀ x, LocallyIntegrable (totalRate rate x) volume) :
    ∀ (k : ℕ) (x : X), Measurable fun p : ℝ≥0∞ × (ℕ → ℝ × ℝ) => event rate next k x p.1 p.2
  | 0, x => by
    have hz : Measurable fun p : ℝ≥0∞ × (ℕ → ℝ × ℝ) => (p.1, p.2 0) :=
      measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    exact ((measurable_eventTime hr0 hri x).comp hz).prodMk
      ((measurable_eventMark hr0 hrm hri x).comp hz)
  | k + 1, x => by
    have hG : Measurable fun q : Y × (ℝ≥0∞ × (ℕ → ℝ × ℝ)) =>
        event rate next k (next x q.1) q.2.1 q.2.2 :=
      measurable_from_prod_countable_right fun y => measurable_event hr0 hrm hri k (next x y)
    have hz : Measurable fun p : ℝ≥0∞ × (ℕ → ℝ × ℝ) => (p.1, p.2 0) :=
      measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    exact hG.comp (((measurable_eventMark hr0 hrm hri x).comp hz).prodMk
      (((measurable_eventTime hr0 hri x).comp hz).prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply (i + 1)).comp measurable_snd)))

/- The event sets, with a time window that may depend on the starting time, are jointly
measurable in the starting time and the inputs. -/
lemma measurableSet_eventSet_param (hr0 : ∀ x t y, 0 ≤ rate x t y)
    (hrm : ∀ x y, Measurable fun t => rate x t y)
    (hri : ∀ x, LocallyIntegrable (totalRate rate x) volume) (x : X) (K : ℕ) (y : Fin K → Y)
    {C : Set (ℝ≥0∞ × (Fin K → ℝ))} (hC : MeasurableSet C) :
    MeasurableSet {p : ℝ≥0∞ × (ℕ → ℝ × ℝ) |
      (∀ i : Fin K, (event rate next i x p.1 p.2).1 ≠ ⊤ ∧
        (event rate next i x p.1 p.2).2 = y i) ∧
      (p.1, fun i : Fin K => (event rate next i x p.1 p.2).1.toReal) ∈ C ∧
      (event rate next K x p.1 p.2).1 = ⊤} := by
  have hev := measurable_event (next := next) hr0 hrm hri
  simp only [ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      ((hev i x).fst (measurableSet_singleton ⊤)).compl.inter
        ((hev i x).snd (measurableSet_singleton (y i)))
  · exact hC.preimage (measurable_fst.prodMk (Measurable.of_eval fun i =>
      (hev i x).fst.ennreal_toReal))
  · exact (hev K x).fst (measurableSet_singleton ⊤)

lemma measurableSet_eventSet (hr0 : ∀ x t y, 0 ≤ rate x t y)
    (hrm : ∀ x y, Measurable fun t => rate x t y)
    (hri : ∀ x, LocallyIntegrable (totalRate rate x) volume) (x : X) (τ : ℝ≥0∞) (K : ℕ)
    (y : Fin K → Y) {B : Set (Fin K → ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (eventSet rate next x τ K y B) := by
  have h := measurable_prodMk_left (x := τ) (measurableSet_eventSet_param (next := next) hr0 hrm
    hri x K y (MeasurableSet.univ.prod hB))
  convert h using 1
  ext ω
  simp [eventSet]

omit [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/- The cumulative rate `∫_τ^t totalRate x` is jointly measurable in `τ` and `t`. -/
lemma measurable_integral_totalRate (hri : ∀ x, LocallyIntegrable (totalRate rate x) volume)
    (x : X) : Measurable fun p : ℝ × ℝ => ∫ u in p.1..p.2, totalRate rate x u := by
  have hII := intervalIntegrable_of_locallyIntegrable (hri x)
  have hc := intervalIntegral.continuous_primitive hII 0
  have : (fun p : ℝ × ℝ => ∫ u in p.1..p.2, totalRate rate x u) =
      fun p => (∫ u in (0 : ℝ)..p.2, totalRate rate x u) - ∫ u in (0 : ℝ)..p.1, totalRate rate x u
      := by
    funext p
    rw [intervalIntegral.integral_interval_sub_left (hII 0 p.2) (hII 0 p.1)]
  rw [this]
  exact ((hc.comp continuous_snd).sub (hc.comp continuous_fst)).measurable

omit [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/- The density is jointly measurable in the starting time and the event times. -/
theorem measurable_density (hrm : ∀ x y, Measurable fun t => rate x t y)
    (hri : ∀ x, LocallyIntegrable (totalRate rate x) volume) :
    ∀ (K : ℕ) (x : X) (y : Fin K → Y),
      Measurable fun p : ℝ × (Fin K → ℝ) => density rate next K x p.1 y p.2
  | 0, x, y => by
    have hanti : Antitone fun τ : ℝ =>
        ∫⁻ u in Ioi τ, ENNReal.ofReal (totalRate rate x u) := fun a b hab =>
      lintegral_mono_set (Ioi_subset_Ioi hab)
    have hmono : Monotone fun τ : ℝ =>
        EReal.exp (-((∫⁻ u in Ioi τ, ENNReal.ofReal (totalRate rate x u) : ℝ≥0∞) : EReal)) :=
      fun a b hab => EReal.exp_monotone (EReal.neg_le_neg_iff.2
        (EReal.coe_ennreal_le_coe_ennreal_iff.2 (hanti hab)))
    exact hmono.measurable.comp measurable_fst
  | K + 1, x, y => by
    have hpair : Measurable fun p : ℝ × (Fin (K + 1) → ℝ) => (p.2 0, Fin.tail p.2) :=
      ((measurable_pi_apply 0).comp measurable_snd).prodMk
        (Measurable.of_eval fun j : Fin K => (measurable_pi_apply j.succ).comp measurable_snd)
    simp only [density]
    refine Measurable.mul ?_ ((measurable_density hrm hri K (next x (y 0)) (Fin.tail y)).comp
      hpair)
    simp only [indicator_apply, mem_Ioi]
    refine Measurable.ite (measurableSet_lt measurable_fst
      ((measurable_pi_apply 0).comp measurable_snd)) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp (((hrm x (y 0)).comp
      ((measurable_pi_apply 0).comp measurable_snd)).mul
      ((measurable_integral_totalRate hri x).comp (measurable_fst.prodMk
        ((measurable_pi_apply 0).comp measurable_snd))).neg.exp)

end Measurability

/-! ### The likelihood of the events -/

section Likelihood

variable [MeasurableSpace Y] [MeasurableSingletonClass Y] {rate : X → ℝ → Y → ℝ}
  {next : X → Y → X}

private lemma piFinSuccAbove_symm_eq_cons (K : ℕ) (p : ℝ × (Fin K → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) 0).symm p = Fin.cons p.1 p.2 := by
  simp [MeasurableEquiv.piFinSuccAbove]

private lemma measurable_cons (K : ℕ) :
    Measurable fun p : ℝ × (Fin K → ℝ) => (Fin.cons p.1 p.2 : Fin (K + 1) → ℝ) := by
  have := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) 0).symm.measurable
  convert this using 1
  funext p
  exact (piFinSuccAbove_symm_eq_cons K p).symm

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- The first step of the event set: after a first event at a finite time with the prescribed
first mark, the remaining events form an event set of the process restarted there. -/
private lemma seqCons_mem_eventSet_iff (x : X) (τ : ℝ≥0∞) (z : ℝ × ℝ) (ω : ℕ → ℝ × ℝ) (K : ℕ)
    (y : Fin (K + 1) → Y) (B : Set (Fin (K + 1) → ℝ)) :
    seqCons z ω ∈ eventSet rate next x τ (K + 1) y B ↔
      (eventTime rate x τ z ≠ ⊤ ∧ eventMark rate x τ z = y 0) ∧
        ω ∈ eventSet rate next (next x (y 0)) (eventTime rate x τ z) K (Fin.tail y)
          {s | (Fin.cons (eventTime rate x τ z).toReal s : Fin (K + 1) → ℝ) ∈ B} := by
  have h0 : event rate next 0 x τ (seqCons z ω) = (eventTime rate x τ z, eventMark rate x τ z) :=
    rfl
  have hs : ∀ j : ℕ, event rate next (j + 1) x τ (seqCons z ω) =
      event rate next j (next x (eventMark rate x τ z)) (eventTime rate x τ z) ω := fun j => rfl
  have htimes : (fun i : Fin (K + 1) => (event rate next i x τ (seqCons z ω)).1.toReal) =
      Fin.cons (eventTime rate x τ z).toReal fun j : Fin K =>
        (event rate next j (next x (eventMark rate x τ z)) (eventTime rate x τ z) ω).1.toReal := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h0]
    · simp only [Fin.cons_succ, Fin.val_succ, hs]
  simp only [eventSet, mem_ofPred_eq, Fin.forall_fin_succ, Fin.val_zero, h0, Fin.val_succ, hs,
    htimes, Fin.tail]
  constructor
  · rintro ⟨⟨⟨ht, hm⟩, hrest⟩, hB, hlast⟩
    rw [hm] at hrest hB hlast
    exact ⟨⟨ht, hm⟩, hrest, hB, hlast⟩
  · rintro ⟨⟨ht, hm⟩, hrest, hB, hlast⟩
    rw [← hm] at hrest hB hlast
    exact ⟨⟨⟨ht, hm⟩, hrest⟩, hB, hlast⟩

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- The density of the first event, mark included: the total-rate density times the
probability of the mark. -/
private lemma ofReal_mul_markProb (hr0 : ∀ x t y, 0 ≤ rate x t y) (x : X) (t c : ℝ) (y : Y)
    (hc : 0 ≤ c) :
    ENNReal.ofReal (totalRate rate x t * c) *
        volume.restrict (Ioc (0 : ℝ) 1)
          {v | finSelect (Classical.arbitrary Y) (markWeight rate x t) v = y} =
      ENNReal.ofReal (rate x t y * c) := by
  rcases (totalRate_nonneg hr0 x t).eq_or_lt with h0 | hpos
  · have hy : rate x t y = 0 := le_antisymm
      (h0 ▸ Finset.single_le_sum (fun y _ => hr0 x t y) (Finset.mem_univ y)) (hr0 x t y)
    rw [← h0, hy, zero_mul, ENNReal.ofReal_zero, zero_mul]
  · have hw0 : ∀ y, 0 ≤ markWeight rate x t y := fun y => div_nonneg (hr0 x t y) hpos.le
    have hw1 : ∑ y, markWeight rate x t y = 1 := by
      simp only [markWeight, ← Finset.sum_div]
      exact div_self hpos.ne'
    rw [Measure.restrict_apply' measurableSet_Ioc, volume_finSelect_eq hw0 hw1,
      ← ENNReal.ofReal_mul (mul_nonneg hpos.le hc), markWeight]
    congr 1
    field_simp

/-- **The likelihood of a marked point process with history-dependent rates.** For the process
started in state `x` at time `τ ≥ 0`, the probability of exactly `K` events, with marks `y` and
times in a measurable set `B`, is the integral of `density` over `B`. The rates are
nonnegative, measurable in time, with locally integrable total rates. -/
theorem measure_eventSet (hr0 : ∀ x t y, 0 ≤ rate x t y)
    (hrm : ∀ x y, Measurable fun t => rate x t y)
    (hri : ∀ x, LocallyIntegrable (totalRate rate x) volume) :
    ∀ (K : ℕ) (x : X) {τ : ℝ}, 0 ≤ τ → ∀ (y : Fin K → Y) {B : Set (Fin K → ℝ)},
      MeasurableSet B →
        inputMeasure (eventSet rate next x (ENNReal.ofReal τ) K y B) =
          ∫⁻ t in B, density rate next K x τ y t
  | 0, x, τ, hτ, y, B, hB => by
    have hτ' : (ENNReal.ofReal τ).toReal = τ := ENNReal.toReal_ofReal hτ
    have htime : ∀ z : ℝ × ℝ, eventTime rate x (ENNReal.ofReal τ) z =
        hazardTime (totalRate rate x) τ z.1 := fun z => by
      simp [eventTime, hτ']
    by_cases hb : (isEmptyElim : Fin 0 → ℝ) ∈ B
    · have hBu : B = univ := eq_univ_of_forall fun t => by
        rwa [Subsingleton.elim t isEmptyElim]
      subst hBu
      have hset : eventSet rate next x (ENNReal.ofReal τ) 0 y univ =
          (fun ω : ℕ → ℝ × ℝ => ω 0) ⁻¹'
            ((hazardTime (totalRate rate x) τ ⁻¹' {⊤}) ×ˢ (univ : Set ℝ)) := by
        ext ω
        simp [eventSet, event, htime]
      have hA : MeasurableSet ((hazardTime (totalRate rate x) τ ⁻¹' {⊤}) ×ˢ (univ : Set ℝ)) :=
        (measurable_hazardTime_right (totalRate_nonneg hr0 x) (hri x) τ
          (measurableSet_singleton ⊤)).prod MeasurableSet.univ
      rw [hset, ← Measure.map_apply (μ := inputMeasure) (f := fun ω : ℕ → ℝ × ℝ => ω 0)
          (measurable_pi_apply (X := fun _ : ℕ => ℝ × ℝ) 0) hA,
        inputMeasure, Measure.infinitePi_map_eval, stepLaw, Measure.prod_prod, measure_univ,
        mul_one, Measure.restrict_univ]
      simp only [density]
      rw [lintegral_const, volume_pi, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
        mul_one]
      exact expMeasure_hazardTime_eq_top (totalRate_nonneg hr0 x) (hri x) τ
    · have hBe : B = ∅ := eq_empty_of_forall_notMem fun t ht =>
        hb (Subsingleton.elim t isEmptyElim ▸ ht)
      subst hBe
      simp [eventSet]
  | K + 1, x, τ, hτ, y, B, hB => by
    classical
    have hτ' : (ENNReal.ofReal τ).toReal = τ := ENNReal.toReal_ofReal hτ
    set τ' := ENNReal.ofReal τ with hτ'def
    -- the restarted event sets, as a function of the restart time
    set C : Set (ℝ≥0∞ × (Fin K → ℝ)) :=
      {p | (Fin.cons p.1.toReal p.2 : Fin (K + 1) → ℝ) ∈ B} with hC
    have hCm : MeasurableSet C :=
      hB.preimage ((measurable_cons K).comp (measurable_fst.ennreal_toReal.prodMk measurable_snd))
    have hSm := measurableSet_eventSet_param (next := next) hr0 hrm hri (next x (y 0)) K
      (Fin.tail y) hCm
    set G : ℝ≥0∞ → ℝ≥0∞ := fun t' => inputMeasure
      (eventSet rate next (next x (y 0)) t' K (Fin.tail y)
        {s | (Fin.cons t'.toReal s : Fin (K + 1) → ℝ) ∈ B}) with hG
    have hGm : Measurable G := by
      have := measurable_measure_prodMk_left (ν := inputMeasure) hSm
      convert this using 1
      funext t'
      congr 1
    -- the probability of the mark, as a function of the event time
    set U : ℝ≥0∞ → ℝ≥0∞ := fun t' => volume.restrict (Ioc (0 : ℝ) 1)
      {v | finSelect (Classical.arbitrary Y) (markWeight rate x t'.toReal) v = y 0} with hU
    have hUm : Measurable U := by
      have hT : MeasurableSet {p : ℝ≥0∞ × ℝ |
          finSelect (Classical.arbitrary Y) (markWeight rate x p.1.toReal) p.2 = y 0} :=
        (measurable_listSelect (d := Classical.arbitrary Y) (α := ℝ≥0∞)
          (q := fun t' => markWeight rate x t'.toReal)
          (fun y' => (measurable_markWeight hrm x y').comp measurable_id.ennreal_toReal)
          (Finset.univ : Finset Y).toList) (measurableSet_singleton (y 0))
      exact measurable_measure_prodMk_left hT
    set Ψ : ℝ≥0∞ → ℝ≥0∞ := fun t' => if t' ≠ ⊤ then G t' * U t' else 0 with hΨ
    have hΨm : Measurable Ψ :=
      Measurable.ite (measurableSet_singleton ⊤).compl (hGm.mul hUm) measurable_const
    have htime : ∀ z : ℝ × ℝ, eventTime rate x τ' z = hazardTime (totalRate rate x) τ z.1 :=
      fun z => by
        simp only [eventTime, hτ'def, ENNReal.ofReal_ne_top, ↓reduceIte, ENNReal.toReal_ofReal hτ]
    -- step 1: condition on the first step
    rw [inputMeasure_eq_lintegral (measurableSet_eventSet hr0 hrm hri x τ' (K + 1) y hB)]
    simp_rw [seqCons_mem_eventSet_iff]
    have hstep : ∀ z : ℝ × ℝ, inputMeasure {ω | (eventTime rate x τ' z ≠ ⊤ ∧
        eventMark rate x τ' z = y 0) ∧
          ω ∈ eventSet rate next (next x (y 0)) (eventTime rate x τ' z) K (Fin.tail y)
            {s | (Fin.cons (eventTime rate x τ' z).toReal s : Fin (K + 1) → ℝ) ∈ B}} =
        if eventTime rate x τ' z ≠ ⊤ ∧ eventMark rate x τ' z = y 0 then
          G (eventTime rate x τ' z) else 0 := by
      intro z
      split_ifs with hz
      · simp only [hz.1, hz.2, ne_eq, not_false_eq_true, and_self, true_and, ofPred_mem_eq]
        rfl
      · rw [show {ω | (eventTime rate x τ' z ≠ ⊤ ∧ eventMark rate x τ' z = y 0) ∧
          ω ∈ eventSet rate next (next x (y 0)) (eventTime rate x τ' z) K (Fin.tail y)
            {s | (Fin.cons (eventTime rate x τ' z).toReal s : Fin (K + 1) → ℝ) ∈ B}} = ∅ from
          eq_empty_of_forall_notMem fun ω hω => hz hω.1, measure_empty]
    simp_rw [hstep]
    -- step 2: integrate out the uniform variable
    have hm2 : Measurable fun z : ℝ × ℝ =>
        if eventTime rate x τ' z ≠ ⊤ ∧ eventMark rate x τ' z = y 0 then
          G (eventTime rate x τ' z) else 0 := by
      have hz : Measurable fun z : ℝ × ℝ => (τ', z) := measurable_const.prodMk measurable_id
      refine Measurable.ite ?_ (hGm.comp ((measurable_eventTime hr0 hri x).comp hz))
        measurable_const
      exact (((measurable_eventTime hr0 hri x).comp hz) (measurableSet_singleton ⊤)).compl.inter
        (((measurable_eventMark hr0 hrm hri x).comp hz) (measurableSet_singleton (y 0)))
    rw [stepLaw, lintegral_prod _ hm2.aemeasurable]
    have hinner : ∀ e : ℝ, ∫⁻ v, (if eventTime rate x τ' (e, v) ≠ ⊤ ∧
        eventMark rate x τ' (e, v) = y 0 then G (eventTime rate x τ' (e, v)) else 0)
          ∂volume.restrict (Ioc (0 : ℝ) 1) = Ψ (hazardTime (totalRate rate x) τ e) := by
      intro e
      simp only [htime, hΨ, eventMark]
      by_cases he : hazardTime (totalRate rate x) τ e = ⊤
      · simp [he]
      · simp only [he, ne_eq, not_false_eq_true, true_and, ite_true]
        have hmeas : MeasurableSet {v : ℝ | finSelect (Classical.arbitrary Y)
            (markWeight rate x (hazardTime (totalRate rate x) τ e).toReal) v = y 0} :=
          (measurable_listSelect (d := Classical.arbitrary Y) (α := Unit)
            (q := fun _ => markWeight rate x (hazardTime (totalRate rate x) τ e).toReal)
            (fun _ => measurable_const) (Finset.univ : Finset Y).toList).comp
            ((measurable_const (a := ())).prodMk measurable_id) (measurableSet_singleton (y 0))
        rw [← lintegral_indicator_const hmeas]
        refine lintegral_congr fun v => ?_
        simp only [indicator_apply, mem_ofPred_eq]
    simp_rw [hinner]
    -- step 3: integrate out the exponential clock
    rw [lintegral_expMeasure_hazardTime (totalRate_nonneg hr0 x) (measurable_totalRate hrm x)
      (hri x) τ hΨm]
    simp only [hΨ, ne_eq, not_true_eq_false, ite_false, mul_zero, add_zero]
    -- step 4: the right-hand side, split at the first event time
    have hd := measurable_density (next := next) hrm hri (K + 1) x y
    have hdB : Measurable (B.indicator (density rate next (K + 1) x τ y)) :=
      (hd.comp (measurable_const.prodMk measurable_id)).indicator hB
    have hF : Measurable fun p : ℝ × (Fin K → ℝ) =>
        B.indicator (density rate next (K + 1) x τ y) (Fin.cons p.1 p.2) :=
      hdB.comp (measurable_cons K)
    rw [← lintegral_indicator hB,
      ← ((volume_preserving_piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) 0).symm).lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [piFinSuccAbove_symm_eq_cons]
    rw [Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable]
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    have hfac : ∀ s : Fin K → ℝ, B.indicator (density rate next (K + 1) x τ y)
        (Fin.cons t s) = (Ioi τ).indicator (fun s => ENNReal.ofReal
          (rate x s (y 0) * Real.exp (-∫ u in τ..s, totalRate rate x u))) t *
          {s | (Fin.cons t s : Fin (K + 1) → ℝ) ∈ B}.indicator
            (density rate next K (next x (y 0)) t (Fin.tail y)) s := by
      intro s
      by_cases hs : (Fin.cons t s : Fin (K + 1) → ℝ) ∈ B
      · rw [indicator_of_mem hs, indicator_of_mem (show s ∈ {s | (Fin.cons t s :
          Fin (K + 1) → ℝ) ∈ B} from hs)]
        rfl
      · rw [indicator_of_notMem hs, indicator_of_notMem (show s ∉ {s | (Fin.cons t s :
          Fin (K + 1) → ℝ) ∈ B} from hs), mul_zero]
    simp_rw [hfac]
    have hdK := measurable_density (next := next) hrm hri K (next x (y 0)) (Fin.tail y)
    have hsl : MeasurableSet {s : Fin K → ℝ | (Fin.cons t s : Fin (K + 1) → ℝ) ∈ B} :=
      ((measurable_cons K).comp (measurable_const.prodMk measurable_id)) hB
    have hmK : Measurable (density rate next K (next x (y 0)) t (Fin.tail y)) :=
      hdK.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ (hmK.indicator hsl), lintegral_indicator hsl]
    by_cases ht : t ∈ Ioi τ
    · have ht0 : 0 ≤ t := hτ.trans (le_of_lt ht)
      rw [indicator_of_mem ht, indicator_of_mem ht]
      have hne : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
      simp only [hne, not_false_eq_true, ite_true, hG, hU, ENNReal.toReal_ofReal ht0]
      rw [measure_eventSet hr0 hrm hri K (next x (y 0)) ht0 (Fin.tail y) hsl]
      rw [mul_comm (∫⁻ _ in _, _), ← mul_assoc, ofReal_mul_markProb hr0 x t _ (y 0)
        (Real.exp_pos _).le]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]

end Likelihood

/-! ### Jacod's closed form of the density -/

section ClosedForm

variable {rate : X → ℝ → Y → ℝ} {next : X → Y → X}

/-- A tuple is strictly increasing iff its later entries exceed its first one and its tail is
strictly increasing. -/
private lemma strictMono_iff_head_tail {K : ℕ} (t : Fin (K + 1) → ℝ) :
    StrictMono t ↔ (∀ j : Fin K, t 0 < t j.succ) ∧ StrictMono (Fin.tail t) := by
  constructor
  · intro h
    exact ⟨fun j => h (Fin.succ_pos j), fun a b hab => h (Fin.succ_lt_succ_iff.2 hab)⟩
  · rintro ⟨h0, ht⟩ a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ j => exact h0 j
    | succ i =>
      induction b using Fin.cases with
      | zero => exact absurd hab (not_lt.2 (Fin.zero_le _))
      | succ j => exact ht (Fin.succ_lt_succ_iff.1 hab)

/-- `exp (-(a + b)) = exp (-a) exp (-b)` for a finite `a`, with `exp (-⊤) = 0`. -/
private lemma ereal_exp_neg_add {a b : ℝ≥0∞} (ha : a ≠ ⊤) :
    EReal.exp (-((a + b : ℝ≥0∞) : EReal)) =
      EReal.exp (-(a : EReal)) * EReal.exp (-(b : EReal)) := by
  rw [EReal.coe_ennreal_add, EReal.neg_add (Or.inl (EReal.coe_ennreal_ne_bot a))
    (Or.inl (EReal.coe_ennreal_eq_top_iff.not.2 ha)), sub_eq_add_neg, EReal.exp_add]

/-- `exp (-c)` of a finite nonnegative real, read in `EReal`. -/
private lemma ereal_exp_neg_ofReal {c : ℝ} (hc : 0 ≤ c) :
    EReal.exp (-((ENNReal.ofReal c : ℝ≥0∞) : EReal)) = ENNReal.ofReal (Real.exp (-c)) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hc, ← EReal.coe_neg, EReal.exp_coe]

omit [Nonempty Y] in
/-- **Jacod's formula for the density.** The density of exactly `K` events with marks `y` at
times `t` is `0` unless `τ < t₀ < ⋯ < t_{K-1}`, and is then
`exp (-∫_τ^∞ totalRate (x(u)) u du) ∏_k rate x_k t_k y_k`, where `x(u)` is the state just
before time `u` and `x_k` the state just before the `k`-th event. -/
theorem density_eq (hr0 : ∀ x t y, 0 ≤ rate x t y)
    (hri : ∀ x, LocallyIntegrable (totalRate rate x) volume) :
    ∀ (K : ℕ) (x : X) (τ : ℝ) (y : Fin K → Y) (t : Fin K → ℝ),
      density rate next K x τ y t =
        (if (∀ i, τ < t i) ∧ StrictMono t then 1 else 0) *
          EReal.exp (-((∫⁻ u in Ioi τ, ENNReal.ofReal
            (totalRate rate (stateBefore next K x y t u) u) : ℝ≥0∞) : EReal)) *
          ∏ i, ENNReal.ofReal (rate (stateAt next K x y i) (t i) (y i))
  | 0, x, τ, y, t => by
    have hcond : (∀ i : Fin 0, τ < t i) ∧ StrictMono t :=
      ⟨fun i => i.elim0, fun a _ _ => a.elim0⟩
    simp [density, stateBefore, hcond]
  | K + 1, x, τ, y, t => by
    classical
    rw [density, density_eq hr0 hri K]
    by_cases hτ : τ < t 0
    · have hcond : ((∀ i, τ < t i) ∧ StrictMono t) ↔
          ((∀ j, t 0 < Fin.tail t j) ∧ StrictMono (Fin.tail t)) := by
        rw [strictMono_iff_head_tail, Fin.forall_fin_succ]
        constructor
        · rintro ⟨-, h0, ht⟩; exact ⟨h0, ht⟩
        · rintro ⟨h0, ht⟩; exact ⟨⟨hτ, fun j => hτ.trans (h0 j)⟩, h0, ht⟩
      rw [indicator_of_mem (show t 0 ∈ Ioi τ from hτ), Fin.prod_univ_succ]
      simp only [hcond]
      split_ifs with hc
      · -- split the total rate at the first event
        have hsplit : ∫⁻ u in Ioi τ, ENNReal.ofReal
            (totalRate rate (stateBefore next (K + 1) x y t u) u) =
            ENNReal.ofReal (∫ u in τ..t 0, totalRate rate x u) +
              ∫⁻ u in Ioi (t 0), ENNReal.ofReal (totalRate rate
                (stateBefore next K (next x (y 0)) (Fin.tail y) (Fin.tail t) u) u) := by
          rw [← Ioc_union_Ioi_eq_Ioi hτ.le, lintegral_union measurableSet_Ioi
            (Ioc_disjoint_Ioi le_rfl), ofReal_integral_eq_lintegral (totalRate_nonneg hr0 x)
            (hri x) hτ.le]
          congr 1
          · refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
            simp only [stateBefore, not_lt.2 hu.2, ite_false]
          · refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
            simp only [stateBefore, show t 0 < u from hu, ite_true]
        rw [hsplit, ereal_exp_neg_add ENNReal.ofReal_ne_top,
          ereal_exp_neg_ofReal (intervalIntegral.integral_nonneg hτ.le
            fun u _ => totalRate_nonneg hr0 x u),
          ENNReal.ofReal_mul (hr0 x (t 0) (y 0))]
        simp only [stateAt, Fin.cases_zero, Fin.cases_succ, Fin.tail]
        ring
      · simp
    · rw [indicator_of_notMem (show t 0 ∉ Ioi τ from hτ), zero_mul]
      have : ¬((∀ i, τ < t i) ∧ StrictMono t) := fun h => hτ (h.1 0)
      simp [this]

end ClosedForm

end HazardProcess

end ProbabilityTheory
