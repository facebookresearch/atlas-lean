/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Basic.ENNReal.BigOperators

/-!
# VASS Markov decision processes

A finite table of vector addition edges acts on natural-number counters. A deterministic
controller may use the entire labeled play so far; at a random configuration only enabled
edges contribute to the normalization. At a deadlock there is no game move. The induced
countable Markov chain on finite legal histories repeats the *unchanged history* at a deadlock
solely to encode a finite maximal play as an infinite chain path.

## References

* P. A. Abdulla, R. Ciobanu, R. Mayr, A. Sangnier and J. Sproston, *Qualitative analysis of
  VASS-induced MDPs*, FoSSaCS 2016, LNCS 9634, pp. 319–334. Definitions 1–3 and §2.3 in the
  [arXiv version](https://arxiv.org/abs/1512.08824v2).
-/

@[expose] public section

open Cslib.Probabilistic MeasureTheory Set
open scoped BigOperators ENNReal

namespace Cslib.Games.VASSMarkov

/-- The owner type of a VASS-MDP has two constructors, `controller` and `random`. -/
inductive Owner where
  | controller
  | random
  deriving DecidableEq

/-- A VASS configuration: a control state and a vector of natural counters. -/
@[ext] structure Config (Q : Type*) (n : ℕ) where
  /-- Current control state. -/
  state : Q
  /-- Current values of the counters. -/
  counters : Fin n → ℕ
  deriving DecidableEq

/-- A VASS edge, identified by its source, signed update vector, and target. -/
@[ext] structure Edge (Q : Type*) (n : ℕ) where
  /-- Source control state. -/
  source : Q
  /-- Simultaneous signed additions to the counters. -/
  update : Fin n → ℤ
  /-- Target control state. -/
  target : Q
  deriving DecidableEq

variable {Q : Type*} {n : ℕ}

instance [Countable Q] : Countable (Config Q n) :=
  (show Function.Injective (fun c : Config Q n ↦ (c.state, c.counters)) from
    fun _ _ h ↦ Config.ext (congrArg Prod.fst h) (congrArg Prod.snd h)).countable

instance [Countable Q] : Countable (Edge Q n) :=
  (show Function.Injective (fun e : Edge Q n ↦ (e.source, e.update, e.target)) from
    fun _ _ h ↦ Edge.ext (congrArg Prod.fst h) (congrArg (fun t ↦ t.2.1) h)
      (congrArg (fun t ↦ t.2.2) h)).countable

/-- An edge fits a configuration if its source matches and every updated counter is nonnegative. -/
def Edge.Fits (e : Edge Q n) (c : Config Q n) : Prop :=
  e.source = c.state ∧ ∀ i, 0 ≤ (c.counters i : ℤ) + e.update i

instance [DecidableEq Q] (e : Edge Q n) (c : Config Q n) : Decidable (e.Fits c) :=
  inferInstanceAs (Decidable (_ ∧ ∀ i : Fin n, 0 ≤ (c.counters i : ℤ) + e.update i))

/-- For a legal edge `e` out of `c`, `e.next c` has state `e.target` and counter vector
$i \mapsto \operatorname{toNat}(c_i+e_i)$, where $e_i$ is the signed update at coordinate $i$. -/
def Edge.next (e : Edge Q n) (c : Config Q n) (_ : e.Fits c) : Config Q n :=
  ⟨e.target, fun i ↦ ((c.counters i : ℤ) + e.update i).toNat⟩

/-- The natural counter in the successor represents the exact integer sum. -/
theorem Edge.next_counters (e : Edge Q n) (c : Config Q n) (he : e.Fits c) (i : Fin n) :
    ((e.next c he).counters i : ℤ) = (c.counters i : ℤ) + e.update i :=
  Int.toNat_of_nonneg (he.2 i)

/-- A weighted VASS-MDP has $n>0$ counters, an owner map on the finite control type `Q`, a finite
set $E$ of triples $(q,z,q')$ with $z\in\mathbb{Z}^n$, and a weight map
$w : E\to\mathbb{N}_{>0}$. -/
structure Model (Q : Type*) (n : ℕ) [Finite Q] where
  /-- The source model has at least one counter. -/
  dimension_pos : 0 < n
  /-- The partition into controller and probabilistic states. -/
  owner : Q → Owner
  /-- Finite set of labeled edges. -/
  edges : Finset (Edge Q n)
  /-- Positive integer weights on the table; only probabilistic edges use them. -/
  weight : ↥edges → {w : ℕ // 0 < w}

namespace Model

variable [Finite Q] [DecidableEq Q] (M : Model Q n)

/-- The enabled set at `c` is `M.edges.filter (·.Fits c)`. -/
def enabled (c : Config Q n) : Finset (Edge Q n) := M.edges.filter (·.Fits c)

@[simp] theorem mem_enabled {c : Config Q n} {e : Edge Q n} :
    e ∈ M.enabled c ↔ e ∈ M.edges ∧ e.Fits c := Finset.mem_filter

/-- A labeled game move from `c`: an enabled edge in the table. -/
abbrev Move (c : Config Q n) := ↥(M.enabled c)

/-- For an enabled move `e` at `c`, `M.successor e` is `e.val.next c` with the guard witnessed
by the move's membership in `M.enabled c`. -/
def successor {c : Config Q n} (e : M.Move c) : Config Q n :=
  e.val.next c (M.mem_enabled.mp e.property).2

/-- At a fixed configuration, the resulting configuration determines the enabled edge.
Thus a deterministic successor choice is also a unique labeled move in this model. -/
theorem successor_injective (c : Config Q n) : Function.Injective (M.successor (c := c)) := by
  intro e f h
  have he := (M.mem_enabled.mp e.property).2
  have hf := (M.mem_enabled.mp f.property).2
  apply Subtype.ext
  apply Edge.ext
  · exact he.1.trans hf.1.symm
  · funext i
    have hi := congrArg (fun v : Config Q n ↦ (v.counters i : ℤ)) h
    change ((e.val.next c he).counters i : ℤ) = ((f.val.next c hf).counters i : ℤ) at hi
    rw [Edge.next_counters, Edge.next_counters] at hi
    exact add_left_cancel hi
  · exact congrArg Config.state h

/-- A configuration is deadlocked if it has no enabled moves. -/
def Deadlocked (c : Config Q n) : Prop := M.enabled c = ∅

/-- A VASS-MDP is deadlock free when every configuration has an enabled move. -/
def DeadlockFree : Prop := ∀ c, (M.enabled c).Nonempty

/-- In a P-VASS-MDP the controller cannot change counters. -/
def IsPVASS : Prop :=
  ∀ e ∈ M.edges, M.owner e.source = .controller → e.update = 0

/-- In a 1-VASS-MDP the probabilistic player cannot change counters. -/
def IsOneVASS : Prop :=
  ∀ e ∈ M.edges, M.owner e.source = .random → e.update = 0

/-- A legal finite labeled play, specified by the earlier configuration/edge pairs in
chronological order and its current configuration. -/
inductive IsPlay : List (Config Q n × Edge Q n) → Config Q n → Prop where
  /-- A play of length zero at any configuration. -/
  | initial (c) : IsPlay [] c
  /-- Append one enabled move. -/
  | advance {past c} : IsPlay past c → (e : M.Move c) →
      IsPlay (past ++ [(c, e.val)]) (M.successor e)

/-- A finite history is a legal labeled play, including its final configuration. -/
structure History where
  /-- The earlier configurations and the labels played there, in chronological order. -/
  past : List (Config Q n × Edge Q n)
  /-- The current configuration, with no move played there yet. -/
  current : Config Q n
  /-- Every recorded move was legal at the configuration where it was played. -/
  legal : M.IsPlay past current

instance : Countable M.History :=
  (show Function.Injective (fun h : M.History ↦ (h.past, h.current)) from by
    rintro ⟨p, c, hp⟩ ⟨p', c', hp'⟩ h
    cases h
    rfl).countable

/-- At time zero, `History.start M c` has empty past `[]` and current configuration `c`. -/
def History.start (c : Config Q n) : M.History := ⟨[], c, .initial c⟩

/-- Append one enabled edge label and advance the current configuration. -/
def History.extend (h : M.History) (e : M.Move h.current) : M.History :=
  ⟨h.past ++ [(h.current, e.val)], M.successor e, h.legal.advance e⟩

variable {M} in
/-- Distinct enabled moves give distinct extended histories. -/
theorem History.extend_injective (h : M.History) : Function.Injective (h.extend M) := by
  intro e f heq
  exact M.successor_injective h.current (congrArg History.current heq)

/-- A strategy is a dependent function taking a legal history `h`, a proof that its current
state has owner `controller`, and a proof that `M.enabled h.current` is nonempty, and returning
an element of `M.enabled h.current`. -/
def Strategy := ∀ h : M.History, M.owner h.current.state = .controller →
  (M.enabled h.current).Nonempty → M.Move h.current

instance : Nonempty M.Strategy := ⟨fun _ _ he ↦ ⟨he.choose, he.choose_spec⟩⟩

/-- The weight of an enabled move, as a positive natural number. -/
def moveWeight {c : Config Q n} (e : M.Move c) : ℕ :=
  (M.weight ⟨e.val, (M.mem_enabled.mp e.property).1⟩).val

/-- The denominator for sampling a move: the sum of the weights of only the enabled edges. -/
def totalWeight (c : Config Q n) : ℕ := ∑ e : M.Move c, M.moveWeight e

/-- A nonempty enabled table has positive total weight. -/
theorem totalWeight_pos {c : Config Q n} (hne : (M.enabled c).Nonempty) :
    0 < M.totalWeight c := by
  let : Nonempty (M.Move c) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  exact Finset.sum_pos (fun e _ ↦ (M.weight ⟨e.val, (M.mem_enabled.mp e.property).1⟩).property)
    Finset.univ_nonempty

/-- The random player's distribution on enabled moves, defined only at a non-deadlocked
random configuration. Each enabled edge gets its weight divided by the total enabled weight. -/
noncomputable def randomMove (c : Config Q n) (_ : M.owner c.state = .random)
    (hne : (M.enabled c).Nonempty) : PMF (M.Move c) := by
  refine PMF.ofFinset (fun e ↦ (M.moveWeight e : ℝ≥0∞) / M.totalWeight c) Finset.univ ?_
    (fun _ h ↦ (h (Finset.mem_univ _)).elim)
  have hp : (M.totalWeight c : ℝ≥0∞) ≠ 0 := by exact_mod_cast (M.totalWeight_pos hne).ne'
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← Nat.cast_sum, ← totalWeight, ENNReal.mul_inv_cancel hp (ENNReal.natCast_ne_top _)]

@[simp] theorem randomMove_apply (c : Config Q n) (hr : M.owner c.state = .random)
    (hne : (M.enabled c).Nonempty) (e : M.Move c) :
    M.randomMove c hr hne e = (M.moveWeight e : ℝ≥0∞) / M.totalWeight c := rfl

/-- Every enabled edge at a non-deadlocked random configuration has positive probability. -/
theorem randomMove_pos (c : Config Q n) (hr : M.owner c.state = .random)
    (hne : (M.enabled c).Nonempty) (e : M.Move c) : 0 < M.randomMove c hr hne e := by
  rw [randomMove_apply]
  have hw : 0 < M.moveWeight e := (M.weight ⟨e.val, (M.mem_enabled.mp e.property).1⟩).property
  exact ENNReal.div_pos (by exact_mod_cast hw.ne') (ENNReal.natCast_ne_top _)

private theorem map_apply_injective {α β : Type*} (p : PMF α) (f : α → β)
    (hf : Function.Injective f) (a : α) : p.map f (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact ite_eq_right fun h ↦ hb (hf h.symm)

/-- At a non-deadlocked random configuration `c`, the successor distribution is
`(M.randomMove c hr hne).map M.successor`, with `hr` and `hne` the owner and nonemptiness
proofs. It is the pushforward of the distribution on enabled moves. -/
noncomputable def randomSuccessor (c : Config Q n) (hr : M.owner c.state = .random)
    (hne : (M.enabled c).Nonempty) : PMF (Config Q n) :=
  (M.randomMove c hr hne).map M.successor

/-- A random successor gets precisely the mass of its unique enabled edge. -/
theorem randomSuccessor_apply (c : Config Q n) (hr : M.owner c.state = .random)
    (hne : (M.enabled c).Nonempty) (e : M.Move c) :
    M.randomSuccessor c hr hne (M.successor e) = (M.moveWeight e : ℝ≥0∞) / M.totalWeight c :=
  map_apply_injective _ _ (M.successor_injective c) e

/-- A random successor is possible exactly when some enabled edge leads to it. -/
theorem randomSuccessor_pos_iff (c d : Config Q n) (hr : M.owner c.state = .random)
    (hne : (M.enabled c).Nonempty) :
    0 < M.randomSuccessor c hr hne d ↔ ∃ e : M.Move c, M.successor e = d := by
  rw [randomSuccessor, pos_iff_ne_zero, ← PMF.mem_support_iff, PMF.mem_support_map_iff]
  exact ⟨fun ⟨e, _, he⟩ ↦ ⟨e, he⟩,
    fun ⟨e, he⟩ ↦ ⟨e, (PMF.mem_support_iff _ _).mpr (M.randomMove_pos _ hr hne e).ne', he⟩⟩

/-- For strategy `σ` at history `h`, `transition σ h` is `PMF.pure h` if the enabled set is empty.
At a non-deadlocked controller history it is `PMF.pure (h.extend M (σ h hc hne))`, where `hc`
and `hne` are the controller and nonemptiness proofs. At a non-deadlocked random history it
is the enabled-move distribution pushed forward by `h.extend M`. -/
noncomputable def transition (σ : M.Strategy) (h : M.History) : PMF M.History :=
  if hne : (M.enabled h.current).Nonempty then
    if hc : M.owner h.current.state = .controller then
      PMF.pure (h.extend M (σ h hc hne))
    else
      have hr : M.owner h.current.state = .random := by
        cases he : M.owner h.current.state with
        | controller => exact (hc he).elim
        | random => rfl
      (M.randomMove h.current hr hne).map (h.extend M)
  else PMF.pure h

/-- At a non-deadlocked controller history the chain takes exactly the chosen move. -/
theorem transition_controller (σ : M.Strategy) (h : M.History)
    (hc : M.owner h.current.state = .controller) (hne : (M.enabled h.current).Nonempty) :
    M.transition σ h = PMF.pure (h.extend M (σ h hc hne)) := by
  simp [transition, hne, hc]

/-- At a non-deadlocked random history the chain samples the enabled moves and appends the label. -/
theorem transition_random (σ : M.Strategy) (h : M.History)
    (hr : M.owner h.current.state = .random) (hne : (M.enabled h.current).Nonempty) :
    M.transition σ h = (M.randomMove h.current hr hne).map (h.extend M) := by
  simp [transition, hne, hr]

/-- The mass of a random history extension is exactly the enabled edge's normalized weight. -/
theorem transition_random_apply (σ : M.Strategy) (h : M.History)
    (hr : M.owner h.current.state = .random) (hne : (M.enabled h.current).Nonempty)
    (e : M.Move h.current) :
    M.transition σ h (h.extend M e) = (M.moveWeight e : ℝ≥0∞) / M.totalWeight h.current := by
  rw [M.transition_random σ h hr hne]
  exact map_apply_injective _ _ (h.extend_injective) e

/-- The sole chain transition at a deadlock is the absorbing padding step. -/
theorem transition_deadlocked (σ : M.Strategy) (h : M.History) (hd : M.Deadlocked h.current) :
    M.transition σ h = PMF.pure h := by
  simp [transition, show M.enabled h.current = ∅ from hd]

/-- At a non-deadlocked random history, the possible chain steps are precisely the histories
obtained by appending one enabled label. -/
theorem transition_random_pos_iff (σ : M.Strategy) (h h' : M.History)
    (hr : M.owner h.current.state = .random) (hne : (M.enabled h.current).Nonempty) :
    0 < M.transition σ h h' ↔ ∃ e : M.Move h.current, h.extend M e = h' := by
  rw [M.transition_random σ h hr hne, pos_iff_ne_zero, ← PMF.mem_support_iff,
    PMF.mem_support_map_iff]
  exact ⟨fun ⟨e, _, he⟩ ↦ ⟨e, he⟩,
    fun ⟨e, he⟩ ↦ ⟨e, (PMF.mem_support_iff _ _).mpr (M.randomMove_pos _ hr hne e).ne', he⟩⟩

/-- The strategy-induced chain on legal histories has initial history `History.start M c`,
transition `M.transition σ`, and label map `h ↦ {h.current.state}`. -/
noncomputable def chain (σ : M.Strategy) (c : Config Q n) : DTMC M.History Q where
  initial := History.start M c
  transition := M.transition σ
  label h := {h.current.state}

/-- An outcome of strategy `σ` from `c` is an `InfinitePath` of `D = M.chain σ c` from `D.initial`.
Its entries are legal histories, beginning at `History.start M c`, and each step has positive
probability in `D`. -/
noncomputable abbrev Outcome (σ : M.Strategy) (c : Config Q n) :=
  (M.chain σ c).InfinitePath (M.chain σ c).initial

/-- Once an outcome reaches a deadlock, all later chain states are that same history. -/
theorem Outcome.states_add_eq_of_deadlocked {σ : M.Strategy} {c : Config Q n}
    (p : M.Outcome σ c) (i : ℕ) (hd : M.Deadlocked (p.states i).current) (k : ℕ) :
    p.states (i + k) = p.states i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := p.step_pos (i + k)
    change 0 < M.transition σ (p.states (i + k)) (p.states (i + k + 1)) at hp
    rw [ih, M.transition_deadlocked σ _ hd, pos_iff_ne_zero, ← PMF.mem_support_iff,
      PMF.mem_support_pure_iff] at hp
    exact hp

/-- The measure on outcomes is `D.pathMeasure D.initial` for the induced chain
`D = M.chain σ c`. -/
noncomputable def outcomeMeasure (σ : M.Strategy) (c : Config Q n) : Measure (M.Outcome σ c) :=
  (M.chain σ c).pathMeasure (M.chain σ c).initial

instance (σ : M.Strategy) (c : Config Q n) : IsProbabilityMeasure (M.outcomeMeasure σ c) :=
  inferInstanceAs (IsProbabilityMeasure ((M.chain σ c).pathMeasure (M.chain σ c).initial))

/-- The control-state objective selector has two constructors, `reach` and `repeated`. -/
inductive Objective where
  | reach
  | repeated

/-- For target state $q$ and outcome $p$, write $h_k$ for `p.states k`. The `reach` event is
$\{p\mid \exists k,\ h_k.\mathrm{current.state}=q\}$. The `repeated` event is
$\{p\mid \forall m,\ \exists k\ge m,\ h_k.\mathrm{current.state}=q\ \land\
\mathrm{enabled}(h_k.\mathrm{current})\ne\varnothing\}$. Here `enabled` is the enabled edge set
of the fixed model. -/
def event (o : Objective) (σ : M.Strategy) (c : Config Q n) (target : Q) : Set (M.Outcome σ c) :=
  match o with
  | .reach => {p | ∃ k : ℕ, (p.states k).current.state = target}
  | .repeated => {p | ∀ m : ℕ, ∃ k ≥ m, (p.states k).current.state = target ∧
      (M.enabled (p.states k).current).Nonempty}

/-- Repeated reachability is exactly arbitrarily late target visits along an infinite real
play. The second clause rules out every outcome that ever reaches a deadlock. -/
theorem mem_event_repeated_iff {σ : M.Strategy} {c : Config Q n} {target : Q}
    (p : M.Outcome σ c) : p ∈ M.event .repeated σ c target ↔
    (∀ m : ℕ, ∃ k ≥ m, (p.states k).current.state = target) ∧
      (∀ i : ℕ, ¬M.Deadlocked (p.states i).current) := by
  constructor
  · intro hp
    refine ⟨fun m ↦ ?_, fun i hd ↦ ?_⟩
    · obtain ⟨k, hk, htarget, _⟩ := hp m
      exact ⟨k, hk, htarget⟩
    · obtain ⟨k, hk, _, hlive⟩ := hp i
      have he := Outcome.states_add_eq_of_deadlocked M p i hd (k - i)
      rw [Nat.add_sub_of_le hk] at he
      rw [he, show M.enabled (p.states i).current = ∅ from hd] at hlive
      exact Finset.not_nonempty_empty hlive
  · rintro ⟨hhit, hlive⟩ m
    obtain ⟨k, hk, htarget⟩ := hhit m
    exact ⟨k, hk, htarget, Finset.nonempty_iff_ne_empty.mpr (hlive k)⟩

private theorem measurableSet_at (σ : M.Strategy) (c : Config Q n) (k : ℕ)
    (P : M.History → Prop) : MeasurableSet {p : M.Outcome σ c | P (p.states k)} := by
  let D := M.chain σ c
  let s := D.initial
  have hi : Function.Injective (DTMC.FinitePath.states (D := D) (s := s) (n := k)) := by
    rintro ⟨x, hx, hxp⟩ ⟨y, hy, hyp⟩ h
    cases h
    rfl
  let : Countable (D.FinitePath s k) := hi.countable
  have he : {p : M.Outcome σ c | P (p.states k)} =
      ⋃ q : D.FinitePath s k, ⋃ _ : P (q.states (Fin.last k)), DTMC.cylinder q := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hp
      let q : D.FinitePath s k := ⟨fun i ↦ p.states i, p.starts, fun i ↦ p.step_pos i⟩
      exact ⟨q, hp, DTMC.mem_cylinder_iff.mpr fun _ ↦ rfl⟩
    · rintro ⟨q, hq, hp⟩
      have h := DTMC.mem_cylinder_iff.mp hp (Fin.last k)
      exact h.symm ▸ hq
  rw [he]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ DTMC.measurableSet_cylinder q

/-- Both control-state objectives are measurable in the finite-prefix cylinder σ-algebra. -/
theorem measurableSet_event (o : Objective) (σ : M.Strategy) (c : Config Q n) (target : Q) :
    MeasurableSet (M.event o σ c target) := by
  cases o with
  | reach =>
    have he : M.event .reach σ c target =
        ⋃ k : ℕ, {p : M.Outcome σ c | (p.states k).current.state = target} := by
      ext p
      simp only [event, Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [he]
    exact MeasurableSet.iUnion fun k ↦ M.measurableSet_at σ c k (fun h ↦ h.current.state = target)
  | repeated =>
    have he : M.event .repeated σ c target = ⋂ m : ℕ, ⋃ k : ℕ,
        {p : M.Outcome σ c | m ≤ k ∧ (p.states k).current.state = target ∧
          (M.enabled (p.states k).current).Nonempty} := by
      ext p
      simp only [event, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    rw [he]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun k ↦
      M.measurableSet_at σ c k (fun h ↦ m ≤ k ∧ h.current.state = target ∧
        (M.enabled h.current).Nonempty)

/-- The objective is sure if one strategy wins on every maximal outcome. -/
def Sure (o : Objective) (c : Config Q n) (target : Q) : Prop :=
  ∃ σ : M.Strategy, ∀ p : M.Outcome σ c, p ∈ M.event o σ c target

/-- The objective is almost sure if one strategy attains probability one. -/
def AlmostSure (o : Objective) (c : Config Q n) (target : Q) : Prop :=
  ∃ σ : M.Strategy, M.outcomeMeasure σ c (M.event o σ c target) = 1

/-- The objective is limit sure if the supremum over strategies is one, whether or not attained. -/
def LimitSure (o : Objective) (c : Config Q n) (target : Q) : Prop :=
  (⨆ σ : M.Strategy, M.outcomeMeasure σ c (M.event o σ c target)) = 1

/-- Sure winning implies almost-sure winning for either objective. -/
theorem almostSure_of_sure {o : Objective} {c : Config Q n} {target : Q}
    (hs : M.Sure o c target) : M.AlmostSure o c target := by
  obtain ⟨σ, hσ⟩ := hs
  exact ⟨σ, by rw [Set.eq_univ_of_forall hσ, measure_univ]⟩

/-- Almost-sure winning implies limit-sure winning for either objective. -/
theorem limitSure_of_almostSure {o : Objective} {c : Config Q n} {target : Q}
    (hs : M.AlmostSure o c target) : M.LimitSure o c target := by
  obtain ⟨σ, hσ⟩ := hs
  apply le_antisymm
  · exact iSup_le fun τ ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  · exact hσ ▸ le_iSup (fun τ ↦ M.outcomeMeasure τ c (M.event o τ c target)) σ

end Model
end Cslib.Games.VASSMarkov
