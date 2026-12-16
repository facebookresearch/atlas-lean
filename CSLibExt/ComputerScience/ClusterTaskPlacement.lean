/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.MinMax

/-!
# Cluster task placement by feasibility and scoring

A model of how a cluster scheduler places one pending task: it visits the machines of a cell in a
given order, keeps those that are feasible (every hard constraint holds and the task's demand fits
in the free capacity together with what the evictable lower-priority tasks use), picks a feasible
machine of maximal score, and evicts the evictable tasks in order of increasing priority until the
task fits. With relaxed examination it stops visiting once a supplied predicate on the number of
feasible machines found holds.

## Main definitions

* `ClusterTaskPlacement.Problem`, `ClusterTaskPlacement.evictable`,
  `ClusterTaskPlacement.capacityAfter`, `ClusterTaskPlacement.Feasible`,
  `ClusterTaskPlacement.feasibleCount`, `ClusterTaskPlacement.Examination` and
  `ClusterTaskPlacement.Preemption`: the model and the conditions on a run.
* `ClusterTaskPlacement.clusterTaskPlacement`: a placement run that meets the conditions.

## Implementation notes

The run is built in three steps. The examined list is the shortest prefix of the order at which
the predicate holds, or the whole order. The chosen machine is the first feasible examined machine
of maximal score (`List.argmax`). The evictions are the shortest sufficient prefix of the
evictable tasks sorted by priority (`List.mergeSort`); the whole sorted list suffices because the
machine is feasible.

## References

* [A. Verma, L. Pedrosa, M. Korupolu, D. Oppenheimer, E. Tune and J. Wilkes, *Large-scale cluster
  management at Google with Borg* (§3.2; §3.4, on relaxed randomization)][verma2015borg]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open scoped NNReal

namespace ClusterTaskPlacement

/-- **Placement problem for one pending task.** A placement problem lists the machines of a cell,
without repetition, and gives: which hard constraints each machine satisfies; the demand of the
pending task for each resource; the free capacity of each machine for each resource; the tasks
resident on each machine, without repetition; a priority for each resident task and for the
pending task, larger values meaning higher priority; the usage of each task for each resource;
and, for each machine and task, whether the task may be evicted from the machine. Demands,
capacities and usages lie in $[0, \infty)$, and priorities in $\mathbb{N}$.

Source: introduced here, to model the inputs of the scheduling step of
[A. Verma, L. Pedrosa, M. Korupolu, D. Oppenheimer, E. Tune and J. Wilkes,
*Large-scale cluster management at Google with Borg* (§3.2)][verma2015borg]. -/
structure Problem (Machine Resource Constraint Task : Type*) where
  /-- The machines of the cell. -/
  machines : List Machine
  /-- No machine is listed twice. -/
  machines_nodup : machines.Nodup
  /-- Whether a machine satisfies a hard constraint. -/
  hardConstraint : Machine → Constraint → Prop
  /-- The demand of the pending task for each resource. -/
  demand : Resource → ℝ≥0
  /-- The free capacity of each machine for each resource. -/
  free : Machine → Resource → ℝ≥0
  /-- The tasks resident on each machine. -/
  resident : Machine → List Task
  /-- No machine lists a resident task twice. -/
  resident_nodup : ∀ m, (resident m).Nodup
  /-- The priority of each task; larger values mean higher priority. -/
  priority : Task → ℕ
  /-- The priority of the pending task. -/
  pendingPriority : ℕ
  /-- The usage of each task for each resource. -/
  usage : Task → Resource → ℝ≥0
  /-- Whether a task may be evicted from a machine. -/
  canEvict : Machine → Task → Bool

/-- **Evictable tasks.** The evictable tasks of a machine $m$ are its resident tasks that may be
evicted from $m$ and whose priority is strictly lower than that of the pending task, in the order
in which $m$ lists them.

Source: introduced here, after the evictable tasks of lower priority in the feasibility checking
of [A. Verma, L. Pedrosa, M. Korupolu, D. Oppenheimer, E. Tune and J. Wilkes,
*Large-scale cluster management at Google with Borg* (§3.2)][verma2015borg]. -/
def evictable {Machine Resource Constraint Task : Type*}
    (p : Problem Machine Resource Constraint Task) (m : Machine) : List Task :=
  (p.resident m).filter (fun t =>
    p.canEvict m t && decide (p.priority t < p.pendingPriority))

/-- **Capacity after evictions.** For a machine $m$, a list $E$ of tasks and a resource $j$, the
capacity of $m$ for $j$ after evicting $E$ is the free capacity of $m$ for $j$ plus the sum, over
the tasks of $E$ counted with repetition, of their usages of $j$.

Source: introduced here. -/
def capacityAfter {Machine Resource Constraint Task : Type*}
    (p : Problem Machine Resource Constraint Task) (m : Machine)
    (evicted : List Task) (j : Resource) : ℝ≥0 :=
  p.free m j + (evicted.map (fun t => p.usage t j)).sum

/-- **Feasible machine.** A machine $m$ is feasible for the pending task when it satisfies every
hard constraint and, for every resource $j$, the demand for $j$ is at most the capacity of $m$ for
$j$ after evicting all the evictable tasks of $m$.

Source: introduced here, after the feasibility checking of
[A. Verma, L. Pedrosa, M. Korupolu, D. Oppenheimer, E. Tune and J. Wilkes,
*Large-scale cluster management at Google with Borg* (§3.2)][verma2015borg]. -/
def Feasible {Machine Resource Constraint Task : Type*}
    (p : Problem Machine Resource Constraint Task) (m : Machine) : Prop :=
  (∀ h, p.hardConstraint m h) ∧
    ∀ j, p.demand j ≤ capacityAfter p m (evictable p m) j

/-- **Number of feasible machines.** The number of entries of a list of machines that are
feasible, counted with repetition.

Source: introduced here. -/
noncomputable def feasibleCount {Machine Resource Constraint Task : Type*}
    (p : Problem Machine Resource Constraint Task) (examined : List Machine) : ℕ := by
  classical
  exact examined.countP (fun m => decide (Feasible p m))

/-- **Examination of machines.** Let $O$ be a visitation order of machines, $L$ a list of
machines and $P$ a predicate on natural numbers. In full examination, $L$ is an examination of
$O$ when $L = O$. In relaxed examination, $L$ is an examination of $O$ when $L$ is a prefix of $O$,
either $L = O$ or $P$ holds of the number of feasible machines of $L$, and $P$ fails of that number
for every prefix of $O$ shorter than $L$.

Source: introduced here, after the relaxed randomization of
[A. Verma, L. Pedrosa, M. Korupolu, D. Oppenheimer, E. Tune and J. Wilkes,
*Large-scale cluster management at Google with Borg* (§3.4)][verma2015borg]. -/
def Examination {Machine Resource Constraint Task : Type*}
    (p : Problem Machine Resource Constraint Task) (order examined : List Machine)
    (relaxed : Bool) (enough : ℕ → Prop) : Prop :=
  examined.IsPrefix order ∧
    if relaxed then
      (examined = order ∨ enough (feasibleCount p examined)) ∧
        ∀ k, k < examined.length → ¬enough (feasibleCount p (order.take k))
    else examined = order

/-- **Preemption list.** A list $E$ of tasks is a preemption list for a machine $m$ when some
ordering of the evictable tasks of $m$ by nondecreasing priority has $E$ as a prefix, the demand
for every resource is at most the capacity of $m$ after evicting $E$, and this fails for some
resource after evicting any shorter prefix of $E$.

Source: introduced here, after the preemption step of
[A. Verma, L. Pedrosa, M. Korupolu, D. Oppenheimer, E. Tune and J. Wilkes,
*Large-scale cluster management at Google with Borg* (§3.2)][verma2015borg], in which the
scheduler removes tasks of lower priority, least important first, until the new task fits. -/
def Preemption {Machine Resource Constraint Task : Type*}
    (p : Problem Machine Resource Constraint Task) (m : Machine)
    (evicted : List Task) : Prop :=
  ∃ ordered : List Task,
    ordered.Perm (evictable p m) ∧
    ordered.Pairwise (fun a b => p.priority a ≤ p.priority b) ∧
    evicted.IsPrefix ordered ∧
    (∀ j, p.demand j ≤ capacityAfter p m evicted j) ∧
    ∀ k, k < evicted.length →
      ¬(∀ j, p.demand j ≤ capacityAfter p m (evicted.take k) j)

end ClusterTaskPlacement

end

public section

open scoped NNReal

namespace ClusterTaskPlacement

section Helpers

variable {Machine Resource Constraint Task : Type*}

/-- The examined list: in relaxed examination the shortest prefix of `order` at which `enough`
holds of the feasible count, or `order` when no prefix qualifies; in full examination `order`. -/
private noncomputable def examinedList (p : Problem Machine Resource Constraint Task)
    (order : List Machine) (relaxed : Bool) (enough : ℕ → Prop) : List Machine :=
  open Classical in
  if relaxed then
    if h : ∃ k, k ≤ order.length ∧ enough (feasibleCount p (order.take k)) then
      order.take (Nat.find h)
    else order
  else order

private theorem examination_examinedList (p : Problem Machine Resource Constraint Task)
    (order : List Machine) (relaxed : Bool) (enough : ℕ → Prop) :
    Examination p order (examinedList p order relaxed enough) relaxed enough := by
  classical
  cases relaxed with
  | false => simp [Examination, examinedList]
  | true =>
    simp only [Examination, examinedList, ↓reduceIte]
    split_ifs with h
    · have hk := Nat.find_spec h
      refine ⟨List.take_prefix _ _, Or.inr hk.2, fun k hk' he => ?_⟩
      rw [List.length_take, Nat.min_eq_left hk.1] at hk'
      exact Nat.find_min h hk' ⟨by omega, he⟩
    · exact ⟨List.prefix_refl _, Or.inl rfl, fun k hk he => h ⟨k, hk.le, he⟩⟩

/-- The feasible machines of `examined`, in order. -/
private noncomputable def feasibleExamined (p : Problem Machine Resource Constraint Task)
    (examined : List Machine) : List {m : Machine // Feasible p m} :=
  open Classical in
  examined.filterMap fun m => if h : Feasible p m then some ⟨m, h⟩ else none

private theorem mem_feasibleExamined {p : Problem Machine Resource Constraint Task}
    {examined : List Machine} {m : {m : Machine // Feasible p m}} :
    m ∈ feasibleExamined p examined ↔ m.val ∈ examined := by
  classical
  simp only [feasibleExamined, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    split_ifs at h with hf
    cases h
    exact ha
  · exact fun hm => ⟨m.val, hm, by simp [m.property]⟩

/-- The evictable tasks of `m`, sorted by nondecreasing priority. -/
private def byPriority (p : Problem Machine Resource Constraint Task) (m : Machine) : List Task :=
  (evictable p m).mergeSort fun a b => decide (p.priority a ≤ p.priority b)

private theorem byPriority_perm (p : Problem Machine Resource Constraint Task) (m : Machine) :
    (byPriority p m).Perm (evictable p m) :=
  List.mergeSort_perm _ _

private theorem byPriority_pairwise (p : Problem Machine Resource Constraint Task) (m : Machine) :
    (byPriority p m).Pairwise fun a b => p.priority a ≤ p.priority b := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (p.priority a ≤ p.priority b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simpa using Nat.le_total (p.priority a) (p.priority b)) (evictable p m)
  exact h.imp fun hab => by simpa using hab

private theorem capacityAfter_perm (p : Problem Machine Resource Constraint Task) (m : Machine)
    {l₁ l₂ : List Task} (h : l₁.Perm l₂) (j : Resource) :
    capacityAfter p m l₁ j = capacityAfter p m l₂ j := by
  simp only [capacityAfter, (h.map _).sum_eq]

private theorem exists_sufficient_take (p : Problem Machine Resource Constraint Task)
    (m : {m : Machine // Feasible p m}) :
    ∃ k, ∀ j, p.demand j ≤ capacityAfter p m.val ((byPriority p m.val).take k) j :=
  ⟨(byPriority p m.val).length, fun j => by
    rw [List.take_length, capacityAfter_perm p m.val (byPriority_perm p m.val)]
    exact m.property.2 j⟩

/-- The evictions on a feasible machine: the shortest sufficient prefix of `byPriority`. -/
private noncomputable def evictions (p : Problem Machine Resource Constraint Task)
    (m : {m : Machine // Feasible p m}) : List Task :=
  (byPriority p m.val).take (@Nat.find _ (Classical.decPred _) (exists_sufficient_take p m))

private theorem preemption_evictions (p : Problem Machine Resource Constraint Task)
    (m : {m : Machine // Feasible p m}) : Preemption p m.val (evictions p m) := by
  refine ⟨byPriority p m.val, byPriority_perm p m.val, byPriority_pairwise p m.val,
    List.take_prefix _ _, @Nat.find_spec _ (Classical.decPred _) (exists_sufficient_take p m),
    fun k hk => ?_⟩
  have hk' : k < @Nat.find _ (Classical.decPred _) (exists_sufficient_take p m) :=
    lt_of_lt_of_le hk (List.length_take_le _ _)
  rw [evictions, List.take_take, Nat.min_eq_left hk'.le]
  exact @Nat.find_min _ (Classical.decPred _) _ _ hk'

end Helpers

/-- **Cluster task placement by feasibility and scoring.** A placement run consists of
an examined machine list and an optional pair of a feasible machine and an eviction list.
For a pending task, `Feasible p m` means every hard constraint holds and, for every resource
`j`, demand is at most free capacity plus the sum of allocations of evictable resident tasks.
A resident task is evictable exactly when `p.canEvict m t` is true and its priority is strictly
lower than the pending task's. Quantities are nonnegative real numbers; priorities are natural
numbers, with larger values denoting higher priority.
The cell and each machine's resident tasks are finite lists without repetitions; the cell
may be empty. `Score` is any linearly ordered type, with larger scores preferred.

The examined list is the entire supplied visitation order in full examination, or its first
prefix satisfying `enough` in relaxed examination, exhausting the cell if no earlier prefix
satisfies it. `enough` is a supplied predicate on the feasible count, false at zero; no
numerical threshold is prescribed. `order` is a permutation of the cell representing a
realized random visitation order; no probability distribution is modeled.

The optional placement is absent exactly when no examined machine is feasible. A selected
machine belongs to the examined list and has score at least that of every feasible examined
machine, allowing ties. The supplied score represents preferences, preemption count and
priority, package locality, spreading across power and failure domains, and packing quality;
no formula or weights are specified. Scores are only compared on feasible examined machines.

The eviction list is the first resource-sufficient prefix of a permutation of the selected
machine's evictable tasks in nondecreasing priority order. Every earlier prefix is
insufficient, so no task is evicted when free capacity already suffices. Optimality is
relative to the examined candidates for this one pending task, with no whole-cell or
joint-placement optimality condition.

Source: A. Verma, L. Pedrosa, M. Korupolu, D. Oppenheimer, E. Tune and J. Wilkes,
"Large-scale cluster management at Google with Borg", EuroSys '15 (2015),
[doi:10.1145/2741948.2741964](https://doi.org/10.1145/2741948.2741964), §3.2
("Scheduling") and §3.4 ("Scalability", "Relaxed randomization");
[open copy](https://research.google.com/pubs/archive/43438.pdf). -/
noncomputable def clusterTaskPlacement
    {Machine Resource Constraint Task Score : Type*} [LinearOrder Score]
    (p : Problem Machine Resource Constraint Task)
    (score : {m : Machine // Feasible p m} → Score)
    (order : {ms : List Machine // ms.Perm p.machines})
    (relaxed : Bool) (enough : {e : ℕ → Prop // ¬e 0}) :
    {run : List Machine × Option ({m : Machine // Feasible p m} × List Task) //
      Examination p order.val run.1 relaxed enough.val ∧
      match run.2 with
      | none => ∀ m ∈ run.1, ¬Feasible p m
      | some (m, evicted) =>
          m.val ∈ run.1 ∧
          (∀ (n : Machine), n ∈ run.1 → ∀ hn : Feasible p n,
            score ⟨n, hn⟩ ≤ score m) ∧
          Preemption p m.val evicted} :=
  let examined := examinedList p order.val relaxed enough.val
  let choice := (feasibleExamined p examined).argmax score
  ⟨(examined, choice.map fun m => (m, evictions p m)),
    examination_examinedList p order.val relaxed enough.val, by
      cases hc : choice with
      | none =>
        intro m hm hf
        have hmem : (⟨m, hf⟩ : {m : Machine // Feasible p m}) ∈ feasibleExamined p examined :=
          mem_feasibleExamined.mpr hm
        rw [List.argmax_eq_none.mp hc] at hmem
        exact List.not_mem_nil hmem
      | some m =>
        exact ⟨mem_feasibleExamined.mp (List.argmax_mem hc),
          fun n hn hfn => List.le_of_mem_argmax (mem_feasibleExamined.mpr hn) hc,
          preemption_evictions p m⟩⟩

end ClusterTaskPlacement
