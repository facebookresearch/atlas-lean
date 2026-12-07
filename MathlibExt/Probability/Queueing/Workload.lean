/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith.Frontend

/-! # Single-server workload: deterministic paths and finite means

Workload is the sum of the remaining customer service requirements. Cumulative service to
individual customers and unused server capacity give the aggregate balance laws, without fixing
a service order. The resulting equality of workloads also gives equality of finite means under
an almost-sure coupling of the inputs, including when the workload marginal is stationary.

See I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf),
§9.2 for the preemptive-resume and nonpreemptive comparison and §9.4 around (9.8) for the
workload observation underlying the mean conservation law.
-/

open Filter

namespace MetaMathlibExt.Queueing

@[expose] public section

/-- The local workload laws of a work-conserving single server at unit rate. Arrival times
are nonnegative, nondecreasing and tend to infinity. Initial work and all demands are
nonnegative. The initial backlog is measured at time zero before any arrivals at zero.
`postwork n` includes the demand at index `n` but not any later indexed demands, even those
at the same time. The real-time observation `workload` is specified only at nonnegative times.
At a time with tied arrivals, it observes the workload after the entire batch: earlier ties
have empty half-open gaps.

Source: I. Adan and J. Resing, *Queueing Systems*, §9.4, for the workload laws.
The indexed ties and initial-backlog conventions are specified here. -/
structure IsWorkConservingTrace (arrival demand : ℕ → ℝ) (initial : ℝ)
    (postwork : ℕ → ℝ) (workload : ℝ → ℝ) : Prop where
  arrival_mono : Monotone arrival
  arrival_zero_nonneg : 0 ≤ arrival 0
  arrival_tendsto : Tendsto arrival atTop atTop
  initial_nonneg : 0 ≤ initial
  demand_nonneg : ∀ n, 0 ≤ demand n
  postwork_zero : postwork 0 = max 0 (initial - arrival 0) + demand 0
  postwork_succ : ∀ n, postwork (n + 1) =
    max 0 (postwork n - (arrival (n + 1) - arrival n)) + demand (n + 1)
  workload_before_first : ∀ t, 0 ≤ t → t < arrival 0 → workload t = max 0 (initial - t)
  workload_on_gap : ∀ n t, arrival n ≤ t → t < arrival (n + 1) →
    workload t = max 0 (postwork n - (t - arrival n))

variable {arrival demand : ℕ → ℝ} {initial : ℝ}
  {postwork₁ postwork₂ : ℕ → ℝ} {workload₁ workload₂ : ℝ → ℝ}

/-- For two traces that both satisfy `IsWorkConservingTrace` and have the same arrival times,
demands and initial backlog, the workloads immediately after processing each indexed arrival
agree, including intermediate values at simultaneous arrivals.

Source: Derived here. -/
lemma workloadAtArrival_eq_of_same_arrivals
    (h₁ : IsWorkConservingTrace arrival demand initial postwork₁ workload₁)
    (h₂ : IsWorkConservingTrace arrival demand initial postwork₂ workload₂) :
    postwork₁ = postwork₂ := by
  funext n
  induction n with
  | zero => rw [h₁.postwork_zero, h₂.postwork_zero]
  | succ n ih => rw [h₁.postwork_succ, h₂.postwork_succ, ih]

/-- The real-time workloads of two work-conserving unit-rate traces with the same arrival times,
service demands and initial backlog agree at every `t ≥ 0`. At an arrival time, this is the
workload after all arrivals at that time.

Source: I. Adan and J. Resing, *Queueing Systems*, §9.4, for the workload observation.
The equality for indexed traces is derived here. -/
lemma workload_eq_of_same_arrivals
    (h₁ : IsWorkConservingTrace arrival demand initial postwork₁ workload₁)
    (h₂ : IsWorkConservingTrace arrival demand initial postwork₂ workload₂) :
    Set.EqOn workload₁ workload₂ (Set.Ici 0) := by
  intro t ht
  obtain ⟨i, hi⟩ := tendsto_atTop_atTop.mp h₁.arrival_tendsto (t + 1)
  have hex : ∃ n, t < arrival n := ⟨i, (lt_add_of_pos_right t zero_lt_one).trans_le (hi i le_rfl)⟩
  have hnext := Nat.find_spec hex
  -- The first index strictly after `t` gives either the initial gap or the gap after the last tie.
  cases hj : Nat.find hex with
  | zero =>
    rw [hj] at hnext
    rw [h₁.workload_before_first t ht hnext, h₂.workload_before_first t ht hnext]
  | succ n =>
    rw [hj] at hnext
    have hn : n < Nat.find hex := by simpa only [hj] using Nat.lt_succ_self n
    have hprev : arrival n ≤ t := le_of_not_gt (Nat.find_min hex hn)
    rw [h₁.workload_on_gap n t hprev hnext, h₂.workload_on_gap n t hprev hnext,
      workloadAtArrival_eq_of_same_arrivals h₁ h₂]

/-- The busy times (nonnegative times with strictly positive workload) are the same for two
work-conserving unit-rate traces with the same arrival times, demands and initial backlog.

Source: Derived here. -/
lemma busySet_eq_of_same_arrivals
    (h₁ : IsWorkConservingTrace arrival demand initial postwork₁ workload₁)
    (h₂ : IsWorkConservingTrace arrival demand initial postwork₂ workload₂) :
    {t : ℝ | 0 ≤ t ∧ 0 < workload₁ t} = {t : ℝ | 0 ≤ t ∧ 0 < workload₂ t} := by
  ext t
  change (0 ≤ t ∧ 0 < workload₁ t) ↔ (0 ≤ t ∧ 0 < workload₂ t)
  exact and_congr_right fun ht => by rw [workload_eq_of_same_arrivals h₁ h₂ ht]

private lemma degree_nonneg {ι : Type*} {pool : ι →₀ ℝ} (h : ∀ j, 0 ≤ pool j) :
    0 ≤ pool.degree := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_nonneg (fun j _ ↦ h j)

/-- Customer-level service accounting on a closed gap `[0, duration]` with no new arrivals.
`served s j` records cumulative service to customer `j` by elapsed time `s`, capped by that
customer's starting requirement. Service and unused capacity start at zero and are nondecreasing.
Together they use exactly `s` units of time; unused capacity is positive only if every customer
has been exhausted.
The model permits both nonpreemptive and preemptive-resume service, as well as sharing the unit
capacity among customers; it does not prescribe how that capacity is allocated.

Source: Adan and Resing, *Queueing Systems*, §9.2 for the priority comparison and §9.4 for the
workload balance. The per-customer allocation model here also allows simultaneous sharing. -/
structure ServiceGap {ι : Type*} (duration : ℝ) (pool : ι →₀ ℝ) where
  /-- Cumulative service by customer.

  Source: The formal model is defined here. -/
  served : ℝ → ι →₀ ℝ
  /-- Cumulative unused time.

  Source: The formal model is defined here. -/
  idle : ℝ → ℝ
  duration_nonneg : 0 ≤ duration
  served_zero : served 0 = 0
  idle_zero : idle 0 = 0
  served_mono : ∀ j, MonotoneOn (fun s ↦ served s j) (Set.Icc 0 duration)
  idle_mono : MonotoneOn idle (Set.Icc 0 duration)
  served_le : ∀ s ∈ Set.Icc 0 duration, ∀ j, served s j ≤ pool j
  capacity : ∀ s ∈ Set.Icc 0 duration, (served s).degree + idle s = s
  exhausted_of_idle : ∀ s ∈ Set.Icc 0 duration, 0 < idle s → ∀ j, served s j = pool j

namespace ServiceGap

variable {ι : Type*} {duration : ℝ} {pool : ι →₀ ℝ} (G : ServiceGap duration pool)

/-- The remaining service of each customer is its start-of-gap requirement less service so far.

Source: The formal model is defined here. -/
noncomputable def residual (s : ℝ) : ι →₀ ℝ := pool - G.served s

private lemma served_nonneg {s : ℝ} (hs : s ∈ Set.Icc 0 duration) (j : ι) : 0 ≤ G.served s j := by
  simpa only [G.served_zero, Finsupp.zero_apply] using
    G.served_mono j ⟨le_rfl, G.duration_nonneg⟩ hs hs.1

private lemma residual_eq_zero {s : ℝ} (hs : s ∈ Set.Icc 0 duration) {j : ι} (hj : pool j = 0) :
    G.residual s j = 0 := by
  have hj' : G.served s j = 0 := le_antisymm (hj ▸ G.served_le s hs j) (G.served_nonneg hs j)
  simp [residual, hj, hj']

/-- At elapsed time `0 ≤ s ≤ duration`, the sum of the residual requirements is
`max 0 (pool.degree - s)`: it decreases at unit rate until exhaustion.

Source: Derived here. -/
lemma degree_residual {s : ℝ} (hs : s ∈ Set.Icc 0 duration) :
    (G.residual s).degree = max 0 (pool.degree - s) := by
  have heq : (G.residual s).degree = pool.degree - s + G.idle s := by
    have h := G.capacity s hs
    rw [residual, map_sub]
    linarith
  by_cases hi : 0 < G.idle s
  · have hz : G.residual s = 0 := by
      ext j
      simp [residual, G.exhausted_of_idle s hs hi j]
    rw [hz, map_zero] at heq ⊢
    exact (max_eq_left (by linarith)).symm
  · have hle := G.idle_mono ⟨le_rfl, G.duration_nonneg⟩ hs hs.1
    rw [G.idle_zero] at hle
    have hi0 : G.idle s = 0 := le_antisymm (le_of_not_gt hi) hle
    rw [hi0, add_zero] at heq
    have hn : 0 ≤ (G.residual s).degree :=
      degree_nonneg (fun j ↦ sub_nonneg.mpr (G.served_le s hs j))
    exact heq.trans (max_eq_right (heq ▸ hn)).symm

end ServiceGap

/-- A unit-capacity service schedule with nondecreasing, nonnegative arrival times tending to
infinity and nonnegative demands. Initially present customers use `Sum.inl` labels, and arrival
`n` uses `Sum.inr n`. At each arrival the schedule carries forward each customer's end-of-gap
residual, adding only the new customer's demand. Ties are processed in index order, with no
service between them. Within each gap, cumulative service to each customer is capped by that
customer's starting requirement, and the server idles only after all those requirements are
exhausted. Jobs may be served in any order, with or without preemption and resumption.

Source: I. Adan and J. Resing, *Queueing Systems*, §§9.2 and 9.4, for work-conserving
schedules and remaining work. The labels, gap data, and tied-arrival conventions are defined
here. -/
structure WorkConservingSchedule where
  /-- Time of each indexed arrival.

  Source: The formal model is defined here. -/
  arrival : ℕ → ℝ
  /-- Service requirement of each indexed arrival.

  Source: The formal model is defined here. -/
  demand : ℕ → ℝ
  /-- Remaining requirements at time zero, before any arrivals at zero.

  Source: The formal model is defined here. -/
  initial : (ℕ ⊕ ℕ) →₀ ℝ
  /-- Remaining requirements just after each indexed arrival, before any later ties.

  Source: The formal model is defined here. -/
  post : ℕ → (ℕ ⊕ ℕ) →₀ ℝ
  /-- Service up to, but not including any demand from, the first arrival.

  Source: The formal model is defined here. -/
  initialGap : ServiceGap (arrival 0) initial
  /-- Service from arrival `n` up to, but not including any demand from, arrival `n + 1`.

  Source: The formal model is defined here. -/
  gap : ∀ n, ServiceGap (arrival (n + 1) - arrival n) (post n)
  arrival_mono : Monotone arrival
  arrival_tendsto : Tendsto arrival atTop atTop
  demand_nonneg : ∀ n, 0 ≤ demand n
  initial_fresh : ∀ n, initial (Sum.inr n) = 0
  post_zero : post 0 = initialGap.residual (arrival 0) + Finsupp.single (Sum.inr 0) (demand 0)
  post_succ : ∀ n, post (n + 1) = (gap n).residual (arrival (n + 1) - arrival n) +
    Finsupp.single (Sum.inr (n + 1)) (demand (n + 1))

namespace WorkConservingSchedule

variable (S : WorkConservingSchedule)

/-- A future arrival's label carries no work before that arrival has been processed.

Source: Derived here. -/
lemma post_eq_zero_of_lt {n k : ℕ} (hk : n < k) : S.post n (Sum.inr k) = 0 := by
  induction n with
  | zero =>
    rw [S.post_zero, Finsupp.add_apply,
      S.initialGap.residual_eq_zero ⟨S.initialGap.duration_nonneg, le_rfl⟩ (S.initial_fresh k)]
    simp [Nat.ne_of_lt hk]
  | succ n ih =>
    rw [S.post_succ, Finsupp.add_apply,
      (S.gap n).residual_eq_zero ⟨(S.gap n).duration_nonneg, le_rfl⟩ (ih (Nat.lt_of_succ_lt hk))]
    simp [Nat.ne_of_lt hk]

private lemma exists_arrival_gt (t : ℝ) : ∃ n, t < S.arrival n := by
  obtain ⟨n, hn⟩ := tendsto_atTop_atTop.mp S.arrival_tendsto (t + 1)
  exact ⟨n, (lt_add_of_pos_right t zero_lt_one).trans_le (hn n le_rfl)⟩

/-- Customer residuals at time `t ≥ 0`. At an arrival time this includes all arrivals in its
batch: the first arrival strictly after `t` determines the gap to observe.

Source: The observation rule at tied arrivals is defined here. -/
@[no_expose] noncomputable def residual (t : ℝ) : (ℕ ⊕ ℕ) →₀ ℝ :=
  match Nat.find (exists_arrival_gt S t) with
  | 0 => S.initialGap.residual t
  | n + 1 => (S.gap n).residual (t - S.arrival n)

/-- Residuals before the first arrival come from the initial service gap.

Source: Derived here. -/
lemma residual_before_first {t : ℝ} (ht : t < S.arrival 0) :
    S.residual t = S.initialGap.residual t := by
  have h : Nat.find (exists_arrival_gt S t) = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ ht)
  simp only [residual, h]

/-- Residuals on a half-open arrival gap come from that gap's cumulative customer allocations.

Source: Derived here. -/
lemma residual_on_gap {n : ℕ} {t : ℝ} (hlo : S.arrival n ≤ t) (hhi : t < S.arrival (n + 1)) :
    S.residual t = (S.gap n).residual (t - S.arrival n) := by
  have h : Nat.find (exists_arrival_gt S t) = n + 1 := by
    refine le_antisymm (Nat.find_min' _ hhi) (Nat.succ_le_of_lt ?_)
    exact lt_of_not_ge fun hle ↦
      (not_lt_of_ge ((S.arrival_mono hle).trans hlo)) (Nat.find_spec (exists_arrival_gt S t))
  simp only [residual, h]

/-- Actual workload: the sum of the remaining customer service requirements at time `t ≥ 0`.

Source: I. Adan and J. Resing, *Queueing Systems*, §9.4, for the definition of workload
as the sum of remaining service requirements. -/
noncomputable def workload (t : ℝ) : ℝ := (S.residual t).degree

/-- The local workload laws follow from customer-level unit-capacity service accounting.

Source: Derived here. -/
lemma isWorkConservingTrace :
    IsWorkConservingTrace S.arrival S.demand S.initial.degree
      (fun n ↦ (S.post n).degree) S.workload where
  arrival_mono := S.arrival_mono
  arrival_zero_nonneg := S.initialGap.duration_nonneg
  arrival_tendsto := S.arrival_tendsto
  initial_nonneg := degree_nonneg fun j ↦ by
    have h := S.initialGap.served_le 0 ⟨le_rfl, S.initialGap.duration_nonneg⟩ j
    simpa only [S.initialGap.served_zero, Finsupp.zero_apply] using h
  demand_nonneg := S.demand_nonneg
  postwork_zero := by
    rw [S.post_zero, map_add, Finsupp.degree_single,
      S.initialGap.degree_residual ⟨S.initialGap.duration_nonneg, le_rfl⟩]
  postwork_succ n := by
    rw [S.post_succ, map_add, Finsupp.degree_single,
      (S.gap n).degree_residual ⟨(S.gap n).duration_nonneg, le_rfl⟩]
  workload_before_first t ht hhi := by
    rw [workload, S.residual_before_first hhi, S.initialGap.degree_residual ⟨ht, hhi.le⟩]
  workload_on_gap n t hlo hhi := by
    rw [workload, S.residual_on_gap hlo hhi,
      (S.gap n).degree_residual ⟨sub_nonneg.mpr hlo, sub_le_sub_right hhi.le _⟩]

/-- With the same arrivals and demands and equal total initial work, any two such schedules
have the same actual workload at every nonnegative time, even if their customer residuals differ.

Source: I. Adan and J. Resing, *Queueing Systems*, §9.4, for workload invariance.
The coupled schedule equality under the stated hypotheses is derived here. -/
lemma workload_eqOn_of_same_inputs {S₁ S₂ : WorkConservingSchedule}
    (ha : S₁.arrival = S₂.arrival) (hd : S₁.demand = S₂.demand)
    (hi : S₁.initial.degree = S₂.initial.degree) :
    Set.EqOn S₁.workload S₂.workload (Set.Ici 0) := by
  have h₂ := S₂.isWorkConservingTrace
  rw [← ha, ← hd, ← hi] at h₂
  exact workload_eq_of_same_arrivals S₁.isWorkConservingTrace h₂

/-- With the same arrivals and demands and equal total initial work, two schedules have the same
set of nonnegative times with positive workload and hence the same busy intervals.

Source: Derived here. -/
lemma busySet_eq_of_same_inputs {S₁ S₂ : WorkConservingSchedule}
    (ha : S₁.arrival = S₂.arrival) (hd : S₁.demand = S₂.demand)
    (hi : S₁.initial.degree = S₂.initial.degree) :
    {t : ℝ | 0 ≤ t ∧ 0 < S₁.workload t} = {t : ℝ | 0 ≤ t ∧ 0 < S₂.workload t} := by
  have h₂ := S₂.isWorkConservingTrace
  rw [← ha, ← hd, ← hi] at h₂
  exact busySet_eq_of_same_arrivals S₁.isWorkConservingTrace h₂

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S₁ S₂ : Ω → WorkConservingSchedule}

/-- For two schedules coupled on a common probability space, assume their arrivals, demands
and total initial work agree almost surely. At any fixed nonnegative observation time, if the
first actual residual sum is integrable (including a.e. strong measurability), so is the second,
and their means agree. No stationarity is needed for this same-time comparison.

Source: Derived here. -/
lemma integral_workload_eq_of_ae_same_inputs [IsProbabilityMeasure μ]
    (h : ∀ᵐ ω ∂μ, (S₁ ω).arrival = (S₂ ω).arrival ∧ (S₁ ω).demand = (S₂ ω).demand ∧
      (S₁ ω).initial.degree = (S₂ ω).initial.degree)
    {t : ℝ} (ht : 0 ≤ t) (hInt : Integrable (fun ω ↦ (S₁ ω).workload t) μ) :
    Integrable (fun ω ↦ (S₂ ω).workload t) μ ∧
      (∫ ω, (S₁ ω).workload t ∂μ) = ∫ ω, (S₂ ω).workload t ∂μ := by
  have heq : (fun ω ↦ (S₁ ω).workload t) =ᵐ[μ] (fun ω ↦ (S₂ ω).workload t) :=
    h.mono fun _ ⟨ha, hd, hi⟩ ↦ workload_eqOn_of_same_inputs ha hd hi ht
  exact ⟨hInt.congr heq, integral_congr_ae heq⟩

/-- For two schedules on a common probability space whose arrivals, demands and total initial work
agree almost surely, assume the first workload has a.e. measurable observations and a stationary
marginal law on nonnegative times (its law at each such time is its law at zero). Integrability
at zero suffices for finite means: the first schedule's mean at any nonnegative time equals the
second schedule's mean at any nonnegative time. No existence of a stationary regime is asserted.

Source: I. Adan and J. Resing, *Queueing Systems*, §9.4, for the stationary workload
observation. The coupling and finite-mean result under the stated hypotheses is derived here. -/
lemma stationaryMean_workload_eq_of_ae_same_inputs [IsProbabilityMeasure μ]
    (h : ∀ᵐ ω ∂μ, (S₁ ω).arrival = (S₂ ω).arrival ∧ (S₁ ω).demand = (S₂ ω).demand ∧
      (S₁ ω).initial.degree = (S₂ ω).initial.degree)
    (hMeas : ∀ u, 0 ≤ u → AEMeasurable (fun ω ↦ (S₁ ω).workload u) μ)
    (hStationary : ∀ u, 0 ≤ u → Measure.map (fun ω ↦ (S₁ ω).workload u) μ =
      Measure.map (fun ω ↦ (S₁ ω).workload 0) μ)
    (hInt : Integrable (fun ω ↦ (S₁ ω).workload 0) μ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun ω ↦ (S₁ ω).workload s) μ ∧ Integrable (fun ω ↦ (S₂ ω).workload t) μ ∧
      (∫ ω, (S₁ ω).workload s ∂μ) = ∫ ω, (S₂ ω).workload t ∂μ := by
  let law (u : ℝ) : Measure ℝ := Measure.map (fun ω ↦ (S₁ ω).workload u) μ
  have hId (u : ℝ) : AEStronglyMeasurable (id : ℝ → ℝ) (law u) :=
    stronglyMeasurable_id.aestronglyMeasurable
  have hIntLaw : Integrable (id : ℝ → ℝ) (law 0) :=
    (integrable_map_measure (hId 0) (hMeas 0 le_rfl)).mpr hInt
  have hIntAt (u : ℝ) (hu : 0 ≤ u) : Integrable (fun ω ↦ (S₁ ω).workload u) μ := by
    apply (integrable_map_measure (hId u) (hMeas u hu)).mp
    change Integrable (id : ℝ → ℝ) (law u)
    rw [show law u = law 0 from hStationary u hu]
    exact hIntLaw
  have hLaw (u : ℝ) (hu : 0 ≤ u) : (∫ x, id x ∂law u) = ∫ ω, (S₁ ω).workload u ∂μ :=
    integral_map (hMeas u hu) (hId u)
  have heq : law s = law t := (hStationary s hs).trans (hStationary t ht).symm
  obtain ⟨hInt₂, hMean⟩ := integral_workload_eq_of_ae_same_inputs h ht (hIntAt t ht)
  refine ⟨hIntAt s hs, hInt₂, ?_⟩
  calc
    (∫ ω, (S₁ ω).workload s ∂μ) = ∫ x, id x ∂law s := (hLaw s hs).symm
    _ = ∫ x, id x ∂law t := by rw [heq]
    _ = ∫ ω, (S₂ ω).workload t ∂μ := (hLaw t ht).trans hMean

end WorkConservingSchedule

end

end MetaMathlibExt.Queueing
