/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Kinetic data structure certificates and events

A finite, discrete specification of proof animation, following L. J. Guibas,
[*Kinetic Data Structures: A State of the Art Report*](https://doi.org/10.1201/9781439863886-22),
Sections 2–4. Posted flight plans give object positions on an arc; a separate configuration
function reads those positions. A finite set of simultaneously true certificates proves the
maintained value. The queue specifies the next false sample for each active certificate; at a
shared failure tick one repair deals with all failures at that tick.

The performance predicates use explicit budgets on finite families of fixed-plan runs. For a
family indexed by object count, Guibas's criteria ask for a small budget (polylogarithmic or
subpolynomial); these predicates impose no growth condition. The model also does not require
a uniform bound on the size of an individual support. We do not model continuity, trajectory
description size, root isolation, a heap implementation, or costs of finding failure times.
We do not prove the bounded-degree
algebraic-arc implication, independence of the criteria, or Section 5's kinetic maximum bounds.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.KineticDataStructure

variable {Object Point Cert Value : Type*}

/-- Posted trajectories, indexed by object and evaluated at a discrete time. -/
abbrev FlightPlans (Object Point : Type*) := Object → ℕ → Point

/-- Read all positions from the posted plans at one time. -/
def FlightPlans.positions (plans : FlightPlans Object Point) (t : ℕ) : Object → Point :=
  fun o => plans o t

/-- One certificate test and a finite support: agreement of positions on the support suffices
for the test to give the same answer. The support need not be minimal. -/
structure Certificate (Object Point : Type*) where
  support : Finset Object
  test : (Object → Point) → Bool
  test_congr : ∀ {x y}, (∀ o ∈ support, x o = y o) → test x = test y

/-- A claimed configuration value together with the finite set of certificates used to prove it. -/
structure ProofState (Cert Value : Type*) where
  value : Value
  active : Finset Cert

variable (certificates : Cert → Certificate Object Point)

/-- Whenever all active certificates hold, the claimed value equals the configuration function.
This is a property of the proof state, not of one particular flight plan. -/
def ProofState.Sound (state : ProofState Cert Value) (configuration : (Object → Point) → Value) :
    Prop :=
  ∀ x, (∀ c ∈ state.active, (certificates c).test x = true) → configuration x = state.value

/-- Every active certificate holds at the indicated time under the posted plans. -/
def ProofState.ValidAt (state : ProofState Cert Value) (plans : FlightPlans Object Point)
    (t : ℕ) : Prop :=
  ∀ c ∈ state.active, (certificates c).test (plans.positions t) = true

/-- The least false sample in `(now, stop]`, or `⊤` if there is none. The current sample is
excluded; the search is relative to the posted plans, not to a future plan replacement. -/
def Certificate.failureTime (c : Certificate Object Point) (plans : FlightPlans Object Point)
    (now stop : ℕ) : WithTop ℕ :=
  ((Finset.Ioc now stop).filter fun t => c.test (plans.positions t) = false).min

/-- At a future sample within the horizon strictly before the key, the certificate is true. -/
theorem Certificate.test_eq_true_before_failure (c : Certificate Object Point)
    (plans : FlightPlans Object Point) {now stop t : ℕ} (hnow : now < t) (hstop : t ≤ stop)
    (hkey : (t : WithTop ℕ) < c.failureTime plans now stop) :
    c.test (plans.positions t) = true := by
  by_contra ht
  have hmem : t ∈ (Finset.Ioc now stop).filter fun s => c.test (plans.positions s) = false :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hnow, hstop⟩, Bool.eq_false_of_not_eq_true ht⟩
  exact (not_lt_of_ge (Finset.min_le hmem)) hkey

/-- The queue key of an active certificate is its earliest failure in `(now, stop]`; a first
failure at `stop` has key `stop`. Inactive certificates and those with no failure in the
interval have key `⊤`. No queue representation is fixed. -/
def ProofState.queueKey [DecidableEq Cert] (state : ProofState Cert Value)
    (plans : FlightPlans Object Point) (now stop : ℕ) (c : Cert) : WithTop ℕ :=
  if c ∈ state.active then (certificates c).failureTime plans now stop else ⊤

/-- The minimum across all active keys, or `⊤` if no failure is scheduled. The minimum time
is shared by tied certificates, without choosing a tie-breaking order. -/
def ProofState.nextFailureTime (state : ProofState Cert Value) (plans : FlightPlans Object Point)
    (now stop : ℕ) : WithTop ℕ :=
  state.active.inf fun c => (certificates c).failureTime plans now stop

/-- For a sound proof state, the claimed value is correct at every sample in `(now, stop]`
that is strictly before the next queued failure under the same posted plans. -/
theorem ProofState.configuration_eq_before_nextFailure {state : ProofState Cert Value}
    {configuration : (Object → Point) → Value} (hsound : state.Sound certificates configuration)
    (plans : FlightPlans Object Point) {now stop t : ℕ} (hnow : now < t) (hstop : t ≤ stop)
    (hnext : (t : WithTop ℕ) < state.nextFailureTime certificates plans now stop) :
    configuration (plans.positions t) = state.value := by
  apply hsound
  intro c hc
  exact (certificates c).test_eq_true_before_failure plans hnow hstop
    (hnext.trans_le (Finset.inf_le hc))

/-- The next queue time is the least sample in `(now, stop]` where any active test is false,
or `⊤` if all those tests stay true. -/
theorem ProofState.nextFailureTime_eq_min (state : ProofState Cert Value)
    (plans : FlightPlans Object Point) (now stop : ℕ) :
    state.nextFailureTime certificates plans now stop =
      ((Finset.Ioc now stop).filter fun t =>
        ∃ c ∈ state.active, (certificates c).test (plans.positions t) = false).min := by
  apply le_antisymm
  · apply Finset.le_min
    intro t ht
    obtain ⟨ht, c, hc, hfalse⟩ := Finset.mem_filter.mp ht
    exact (Finset.inf_le hc).trans (Finset.min_le (Finset.mem_filter.mpr ⟨ht, hfalse⟩))
  · apply Finset.le_inf
    intro c hc
    apply Finset.le_min
    intro t ht
    obtain ⟨ht, hfalse⟩ := Finset.mem_filter.mp ht
    exact Finset.min_le (Finset.mem_filter.mpr ⟨ht, c, hc, hfalse⟩)

/-- A tick immediately following `now`, if in range, is the first queued failure exactly when
one of the active certificates is false there. -/
theorem ProofState.nextFailureTime_eq_succ_iff (state : ProofState Cert Value)
    (plans : FlightPlans Object Point) {now stop : ℕ} (hstop : now < stop) :
    state.nextFailureTime certificates plans now stop = (↑(now + 1) : WithTop ℕ) ↔
      ∃ c ∈ state.active, (certificates c).test (plans.positions (now + 1)) = false := by
  rw [state.nextFailureTime_eq_min certificates]
  constructor
  · intro h
    exact (Finset.mem_filter.mp (Finset.mem_of_min h)).2
  · intro h
    refine le_antisymm (Finset.min_le (Finset.mem_filter.mpr ⟨?_, h⟩)) ?_
    · exact Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self _, hstop⟩
    · exact Finset.le_min fun t ht => WithTop.coe_le_coe.mpr <|
        Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).1

/-- The active certificates whose support contains `o`. When the posted plan of `o` changes,
their queue keys are recomputed, even if some recomputed values are unchanged. -/
def affectedCertificates (active : Finset Cert) (o : Object) [DecidableEq Object] : Finset Cert :=
  active.bipartiteBelow (fun c x => x ∈ (certificates c).support) o

/-- Recompute affected keys and carry the other keys over on the same time window. This gives
the new queue exactly, provided the new and old plans agree at every other object. The lemma
concerns scheduling, not whether the certificates hold at the update instant. -/
theorem ProofState.queueKey_update [DecidableEq Cert] [DecidableEq Object]
    (state : ProofState Cert Value) (old new : FlightPlans Object Point) {o : Object}
    (hplans : ∀ x, x ≠ o → new x = old x) (now stop : ℕ) (c : Cert) :
    state.queueKey certificates new now stop c =
      if c ∈ affectedCertificates certificates state.active o then
        (certificates c).failureTime new now stop
      else state.queueKey certificates old now stop c := by
  by_cases hc : c ∈ state.active
  · by_cases ho : o ∈ (certificates c).support
    · simp [queueKey, affectedCertificates, hc, ho]
    · have htest (t : ℕ) : (certificates c).test (new.positions t) =
          (certificates c).test (old.positions t) :=
        (certificates c).test_congr fun x hx =>
          congrFun (hplans x (fun h => ho (h ▸ hx))) t
      simp [queueKey, affectedCertificates, Certificate.failureTime, hc, ho, htest]
  · simp [queueKey, affectedCertificates, hc]

/-- An arc of joint motion with fixed posted plans on the samples `0, …, horizon`. -/
structure MotionArc (Object Point : Type*) where
  plans : FlightPlans Object Point
  horizon : ℕ

/-- The ticks whose two successive samples give different test results, indexed by the earlier
sample. Both true-to-false and false-to-true changes count. -/
def MotionArc.certificateChangeTicks (arc : MotionArc Object Point) (c : Certificate Object Point) :
    Finset ℕ :=
  (Finset.range arc.horizon).filter fun t =>
    c.test (arc.plans.positions t) ≠ c.test (arc.plans.positions (t + 1))

/-- The number of truth-value changes of a certificate along this arc. -/
def MotionArc.certificateChanges (arc : MotionArc Object Point) (c : Certificate Object Point) :
    ℕ :=
  (arc.certificateChangeTicks c).card

/-- Discrete pseudo-algebraicity condition: a common uniform bound for every allowed
certificate on every allowed fixed-plan motion arc. -/
def BoundedCertificateChanges (arcs : Set (MotionArc Object Point)) (allowed : Set Cert)
    (bound : ℕ) : Prop :=
  ∀ arc ∈ arcs, ∀ c ∈ allowed, arc.certificateChanges (certificates c) ≤ bound

/-- A fixed-plan run with sound, valid state at every in-range sample. It may change state only
on a certificate failure. Failures sharing a tick are handled in one batch; this specification
requires a valid replacement proof but does not prescribe a repair algorithm. -/
structure Run (configuration : (Object → Point) → Value) where
  motion : MotionArc Object Point
  state : ℕ → ProofState Cert Value
  sound : ∀ t ≤ motion.horizon, (state t).Sound certificates configuration
  valid : ∀ t ≤ motion.horizon, (state t).ValidAt certificates motion.plans t
  stable : ∀ t < motion.horizon, (state t).ValidAt certificates motion.plans (t + 1) →
    state (t + 1) = state t

namespace Run

variable {certificates} {configuration : (Object → Point) → Value}
variable (run : Run certificates configuration)

/-- The ticks `t` before the horizon on which an active certificate fails at `t + 1`, so one
repair batch must be processed. A false certificate cannot be retained in the valid new state. -/
def repairTicks : Finset ℕ :=
  (Finset.range run.motion.horizon).filter fun t =>
    ∃ c ∈ (run.state t).active, (certificates c).test (run.motion.plans.positions (t + 1)) = false

/-- The ticks `t` before the horizon on which the actual configuration changes at `t + 1`. -/
def externalTicks [DecidableEq Value] : Finset ℕ :=
  (Finset.range run.motion.horizon).filter fun t =>
    configuration (run.motion.plans.positions t) ≠
      configuration (run.motion.plans.positions (t + 1))

/-- In-range repairs with no configuration change; these are internal events. -/
def internalTicks [DecidableEq Value] : Finset ℕ := run.repairTicks \ run.externalTicks

/-- A repair tick is precisely an in-range tick whose next queued failure is at the next sample. -/
theorem mem_repairTicks_iff_nextFailureTime {t : ℕ} : t ∈ run.repairTicks ↔
    t < run.motion.horizon ∧
      (run.state t).nextFailureTime certificates run.motion.plans t run.motion.horizon =
        ((t + 1 : ℕ) : WithTop ℕ) := by
  rw [repairTicks, Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun ht =>
    ((run.state t).nextFailureTime_eq_succ_iff certificates _ ht).symm

/-- A certificate repair must change the proof state: a certificate that is false at the new
sample cannot remain in the active set of a valid state. -/
theorem state_ne_of_mem_repairTicks {t : ℕ} (ht : t ∈ run.repairTicks) :
    run.state (t + 1) ≠ run.state t := by
  obtain ⟨hrange, c, hc, hfalse⟩ := Finset.mem_filter.mp ht
  intro hsame
  have htrue := run.valid (t + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hrange)) c
    (hsame.symm ▸ hc)
  rw [hfalse] at htrue
  contradiction

/-- Every external change forces a repair: if no active test fails, the old sound proof still
certifies the same value at the next sample. -/
theorem externalTicks_subset_repairTicks [DecidableEq Value] :
    run.externalTicks ⊆ run.repairTicks := by
  intro t ht
  obtain ⟨hrange, hchange⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨hrange, ?_⟩
  by_contra hn
  have hsound := run.sound t ((Finset.mem_range.mp hrange).le)
  refine hchange ((hsound _ (run.valid t ((Finset.mem_range.mp hrange).le))).trans
    (hsound _ ?_).symm)
  intro c hc
  cases htest : (certificates c).test (run.motion.plans.positions (t + 1)) with
  | false => exact (hn ⟨c, hc, htest⟩).elim
  | true => rfl

/-- If `allowed` contains every certificate active during a run, the processed batch count is
bounded by the sum of the individual change counts of `allowed` on the same motion arc. A
single batch may have several witnesses, but each witness must actually switch from true to
false between the two samples. -/
theorem card_repairTicks_le_sum_certificateChanges (allowed : Finset Cert)
    (hallowed : ∀ t < run.motion.horizon, (run.state t).active ⊆ allowed) :
    run.repairTicks.card ≤ ∑ c ∈ allowed, run.motion.certificateChanges (certificates c) := by
  calc
    _ ≤ (allowed.biUnion fun c => run.motion.certificateChangeTicks (certificates c)).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨hrange, c, hc, hfalse⟩ := Finset.mem_filter.mp ht
      have hlt := Finset.mem_range.mp hrange
      have htrue := run.valid t hlt.le c hc
      exact Finset.mem_biUnion.mpr ⟨c, hallowed t hlt hc,
        Finset.mem_filter.mpr ⟨hrange, by simp [htrue, hfalse]⟩⟩
    _ ≤ _ := Finset.card_biUnion_le

/-- A common bound on truth-value changes of all potentially active certificates gives an
upper bound of their number times that bound on processed batches along a fixed-plan run. -/
theorem card_repairTicks_le_of_boundedChanges (allowed : Finset Cert)
    (hallowed : ∀ t < run.motion.horizon, (run.state t).active ⊆ allowed)
    {bound : ℕ} (hchanges : ∀ c ∈ allowed, run.motion.certificateChanges (certificates c) ≤ bound) :
    run.repairTicks.card ≤ allowed.card * bound := by
  apply (run.card_repairTicks_le_sum_certificateChanges allowed hallowed).trans
  simpa using (Finset.sum_le_card_nsmul allowed _ bound hchanges)

/-- Per-repair responsiveness budget, for a supplied total cost of updating the proof,
configuration and queue. A time index is the sample just before a repair batch. -/
def ResponsiveWithin (cost : ℕ → ℕ) (budget : ℕ) : Prop :=
  ∀ t ∈ run.repairTicks, cost t ≤ budget

/-- At every sample, each object is in at most `budget` active certificate supports. -/
def LocalWithin [DecidableEq Object] (budget : ℕ) : Prop :=
  ∀ t ≤ run.motion.horizon, ∀ o,
    (affectedCertificates certificates (run.state t).active o).card ≤ budget

/-- At every sample, the proof has at most `n * budget` active certificates, for `n` the
number of objects. -/
def CompactWithin [Fintype Object] (budget : ℕ) : Prop :=
  ∀ t ≤ run.motion.horizon, (run.state t).active.card ≤ Fintype.card Object * budget

end Run

/-- Locality bounds the active set by counting object–certificate incidences twice: every
active certificate contributes at least one incidence and each object contributes at most
`budget`. The nonempty-support hypothesis is necessary for this inference. -/
theorem card_active_le_of_local [DecidableEq Object] [Fintype Object] (active : Finset Cert)
    {budget : ℕ} (hnonempty : ∀ c ∈ active, (certificates c).support.Nonempty)
    (hlocal : ∀ o, (affectedCertificates certificates active o).card ≤ budget) :
    active.card ≤ Fintype.card Object * budget := by
  have h := Finset.card_mul_le_card_mul (s := active) (t := Finset.univ)
    (fun (c : Cert) (o : Object) => o ∈ (certificates c).support) (m := 1)
    (fun c hc => by simpa [Finset.bipartiteAbove] using Finset.card_pos.mpr (hnonempty c hc))
    (fun o _ => hlocal o)
  simpa using h

/-- A local run is compact at the same budget factor when every active support is nonempty. -/
theorem Run.compactWithin_of_localWithin [DecidableEq Object] [Fintype Object]
    {configuration : (Object → Point) → Value} (run : Run certificates configuration) {budget : ℕ}
    (hnonempty : ∀ t ≤ run.motion.horizon, ∀ c ∈ (run.state t).active,
      (certificates c).support.Nonempty) (hlocal : run.LocalWithin budget) :
    run.CompactWithin budget :=
  fun t ht => card_active_le_of_local certificates _ (hnonempty t ht) (hlocal t ht)

section Efficiency

variable {certificates} {configuration : (Object → Point) → Value}
variable {Motion : Type*} [DecidableEq Value]

/-- Weak efficiency at a given factor: the maximum processed count and maximum external
count may be realized on different allowed motions. The empty family has both maxima zero. -/
def WeaklyEfficientWithin (allowed : Finset Motion) (runs : Motion → Run certificates configuration)
    (factor : ℕ) : Prop :=
  (allowed.sup fun m => (runs m).repairTicks.card) ≤
    factor * (allowed.sup fun m => (runs m).externalTicks.card)

/-- Strong efficiency at a given factor: the processed count is bounded using the external
count on the same motion. With zero external events, a finite factor requires zero processed
batches; no division or artificial additive allowance is used. -/
def StronglyEfficientWithin (allowed : Finset Motion)
    (runs : Motion → Run certificates configuration) (factor : ℕ) : Prop :=
  ∀ m ∈ allowed, (runs m).repairTicks.card ≤ factor * (runs m).externalTicks.card

/-- A same-motion bound implies the separate-worst-case bound at the same factor. -/
theorem StronglyEfficientWithin.weaklyEfficientWithin {allowed : Finset Motion}
    {runs : Motion → Run certificates configuration} {factor : ℕ}
    (h : StronglyEfficientWithin allowed runs factor) :
    WeaklyEfficientWithin allowed runs factor := by
  apply Finset.sup_le
  intro m hm
  exact (h m hm).trans
    (Nat.mul_le_mul_left factor (Finset.le_sup (f := fun a => (runs a).externalTicks.card) hm))

end Efficiency

end Cslib.Algorithms.Lean.KineticDataStructure
