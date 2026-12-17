/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith


/-!
# Minimal perturbations enforcing or avoiding a Boolean phenotype

This module defines Boolean regulatory dynamics, perturbation enumeration, breadth-first
search, and a complementary-place Petri net.

## Main results

* `WantedExt.Biology.MinimalPhenotypePerturbationWanted.minimalPerturbation_spec` states
  reachability characterizations, minimum search, cost bounds, and Petri-net correspondence.

Source: G. Karlebach and R. Shamir, "Minimally perturbing a gene regulatory network to avoid
a disease phenotype: the glioma network as a test case", BMC Systems Biology 4 (2010), 15,
Results, "Algorithm", and Figures 1–3, https://doi.org/10.1186/1752-0509-4-15; PMCID: PMC2851584.
-/

@[expose] public section

namespace WantedExt.Biology.MinimalPhenotypePerturbationWanted

abbrev State (n : ℕ) := Fin n → Bool

abbrev Regulation (n : ℕ) := Fin n → State n → Bool

/-- `none` leaves a gene free; `some true` activates it; `some false` represses it.
There is at most one operation per gene. -/
abbrev Perturbation (n : ℕ) := Fin n → Option Bool

def perturbationSize {n : ℕ} (P : Perturbation n) : ℕ :=
  (Finset.univ.filter fun i => (P i).isSome).card

def overwrite {n : ℕ} (P : Perturbation n) (a : State n) : State n :=
  fun i => (P i).getD (a i)

def Consistent {n : ℕ} (P : Perturbation n) (a : State n) : Prop :=
  ∀ i b, P i = some b → a i = b

def updateGene {n : ℕ} (f : Regulation n) (a : State n) (i : Fin n) : State n :=
  Function.update a i (f i a)

def stateGraph {n : ℕ} (f : Regulation n) : Digraph (State n) where
  Adj a b := ∃ i, updateGene f a i = b

def perturbedRegulation {n : ℕ} (f : Regulation n) (P : Perturbation n) :
    Regulation n :=
  fun i a => (P i).getD (f i a)

def perturbedGraph {n : ℕ} (f : Regulation n) (P : Perturbation n) :
    Digraph (State n) where
  Adj a b := (stateGraph f).Adj a b ∧ Consistent P b

noncomputable def perturbedInitial {n : ℕ} (P : Perturbation n)
    (A : Finset (State n)) : Finset (State n) := by
  classical
  exact A.image (overwrite P)

/-- A finite trajectory of `t` steps starts at a state of `A` with activated genes set to
`true` and repressed genes set to `false` by `P`. Each step updates one gene using its
regulation function in `f`, with fixed genes instead assigned their prescribed level.
Updates that leave the state unchanged are allowed. Zero steps are allowed, and values
of `path` after index `t` are unconstrained. -/
def Trajectory {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (A : Finset (State n)) (t : ℕ) (path : ℕ → State n) : Prop :=
  path 0 ∈ perturbedInitial P A ∧
    ∀ i < t, (stateGraph (perturbedRegulation f P)).Adj (path i) (path (i + 1))

def Enforces {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (A B : Finset (State n)) : Prop :=
  ∀ t path, Trajectory f P A t path → ∀ i ≤ t, path i ∈ B

def Avoids {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (A B : Finset (State n)) : Prop :=
  ∀ t path, Trajectory f P A t path → ∀ i ≤ t, path i ∉ B

inductive Goal where
  | enforce
  | avoid
  deriving DecidableEq

def Successful {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (A B : Finset (State n)) (goal : Goal) : Prop :=
  match goal with
  | .enforce => Enforces f P A B
  | .avoid => Avoids f P A B

noncomputable def targetStates {n : ℕ} (B : Finset (State n))
    (goal : Goal) : Finset (State n) := by
  classical
  exact match goal with
    | .enforce => Finset.univ \ B
    | .avoid => B

def TargetReachable {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (A T : Finset (State n)) : Prop :=
  ∃ a ∈ perturbedInitial P A, ∃ b ∈ T,
    Relation.ReflTransGen (perturbedGraph f P).Adj a b

/-- All perturbations with exactly `i` fixed genes, without conflicting operations. -/
def candidates : (n i : ℕ) → List (Perturbation n)
  | 0, 0 => [fun _ => none]
  | 0, _ + 1 => []
  | n + 1, i =>
      (candidates n i).map (fun P => Fin.cases none P) ++
        match i with
        | 0 => []
        | j + 1 => (candidates n j).flatMap fun P =>
            [Fin.cases (some false) P, Fin.cases (some true) P]

def orderedCandidates (n k : ℕ) : List (Perturbation n) :=
  (List.range (min k n + 1)).flatMap (candidates n)

abbrev TestVertex (n : ℕ) := Sum (State n) Bool

/-- The augmented adjacency lists for successor lists `L`, perturbation `P`, initial
states `A`, and targets `T`. The super-source (`inr false`) has edges to the states of
`A` overwritten by `P`; each state has the successors listed by `L` whose destinations
agree with `P`, followed by an edge to the super-sink (`inr true`) exactly when it lies
in `T`. The super-sink has no successors. -/
noncomputable def testAdjacency {n : ℕ} (L : State n → List (State n))
    (P : Perturbation n) (A T : Finset (State n)) :
    TestVertex n → List (TestVertex n) := by
  classical
  exact fun v => match v with
    | .inr false => (perturbedInitial P A).toList.map Sum.inl
    | .inr true => []
    | .inl a => ((L a).filter fun b => decide (Consistent P b)).map Sum.inl ++
        if a ∈ T then [.inr true] else []

/-- Breadth-first exploration of adjacency lists `adj` from a marked set `seen` and a
queue given by `front` and reversed `rear`, returning the marked set and accumulated
charge within the supplied step budget. Dequeuing a vertex marks and enqueues entries
of its adjacency list whose vertices were previously unmarked, charging one plus the
adjacency length plus twice the number of those entries. Reversing a nonempty rear into
an empty front uses one step and charges the rear length plus one. Exploration stops
with no further charge when the budget is zero or both queue lists are empty.
Membership and state bit-mask operations are charged unit cost. -/
noncomputable def bfsAux {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → List V) : ℕ → Finset V → List V → List V → Finset V × ℕ
  | 0, seen, _, _ => (seen, 0)
  | fuel + 1, seen, [], rear =>
      if rear.isEmpty then (seen, 0)
      else
        let r := bfsAux adj fuel seen rear.reverse []
        (r.1, r.2 + rear.length + 1)
  | fuel + 1, seen, v :: front, rear =>
      let fresh := (adj v).filter fun w => w ∉ seen
      let r := bfsAux adj fuel (seen ∪ fresh.toFinset) front (fresh.reverse ++ rear)
      (r.1, r.2 + 1 + (adj v).length + 2 * fresh.length)

noncomputable def bfs {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → List V) (source sink : V) : Bool × ℕ :=
  let r := bfsAux adj (2 * Fintype.card V + 1) {source} [source] []
  (decide (sink ∈ r.1), r.2)

noncomputable def testPerturbation {n : ℕ} (L : State n → List (State n))
    (P : Perturbation n) (A B : Finset (State n)) (goal : Goal) : Bool × ℕ := by
  classical
  exact bfs (testAdjacency L P A (targetStates B goal)) (.inr false) (.inr true)

def graphSize {n : ℕ} (L : State n → List (State n)) : ℕ :=
  Fintype.card (State n) + ∑ a : State n, (L a).length

structure SearchRun (n : ℕ) where
  result : Option (Perturbation n)
  tested : List (Perturbation n)
  cost : ℕ

/-- One BFS per tested perturbation; scanning stops at the first successful candidate.
The additional charge covers construction of the augmented adjacency lists. -/
noncomputable def searchAux {n : ℕ} (L : State n → List (State n))
    (A B : Finset (State n)) (goal : Goal) : List (Perturbation n) → SearchRun n
  | [] => ⟨none, [], 0⟩
  | P :: Ps =>
      let test := testPerturbation L P A B goal
      let charge := test.2 + graphSize L + n + 1
      if test.1 then
        let r := searchAux L A B goal Ps
        ⟨r.result, P :: r.tested, charge + r.cost⟩
      else ⟨some P, [P], charge⟩

/-- Search the perturbations of at most `k` fixed genes in increasing size for successor
lists `L`, initial states `A`, phenotype `B`, and `goal`, using one super-source/super-sink
BFS per tested candidate. Return the first candidate whose target is unreachable, or
`none` if all candidates reach the target, together with the tested prefix and charge.
Each test contributes its BFS charge plus `graphSize L + n + 1`; enumeration adds
`(n + 1)^3 * (number of candidates + 1)` even if the search stops early.
Costs use an explicit graph with indexed states and constant-time visited/target arrays. -/
noncomputable def search {n : ℕ} (L : State n → List (State n))
    (A B : Finset (State n)) (goal : Goal) (k : ℕ) : SearchRun n :=
  let Ps := orderedCandidates n k
  let r := searchAux L A B goal Ps
  { r with cost := r.cost + (n + 1) ^ 3 * (Ps.length + 1) }

def MinimumOrNone {n : ℕ} (f : Regulation n) (A B : Finset (State n))
    (goal : Goal) (k : ℕ) (r : Option (Perturbation n)) : Prop :=
  match r with
  | none => ∀ P, perturbationSize P ≤ k → ¬ Successful f P A B goal
  | some P => perturbationSize P ≤ k ∧ Successful f P A B goal ∧
      ∀ Q, Successful f Q A B goal → perturbationSize P ≤ perturbationSize Q

/-- The essential inputs of a regulation function, detected by changing one Boolean input. -/
noncomputable def regulators {n : ℕ} (f : Regulation n) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => ∃ a, f i (Function.update a j (!(a j))) ≠ f i a

abbrev Place (n : ℕ) := Fin n × Bool

abbrev Marking (n : ℕ) := Place n → ℕ

def encode {n : ℕ} (a : State n) : Marking n :=
  fun p => if a p.1 = p.2 then 1 else 0

def Complementary {n : ℕ} (m : Marking n) : Prop :=
  ∀ i, m (i, false) + m (i, true) = 1

def FixedMarking {n : ℕ} (P : Perturbation n) (m : Marking n) : Prop :=
  ∀ i b, P i = some b → m (i, b) = 1

/-- Local transition data for regulation `f`: the regulated gene, a Boolean context on
exactly that gene's essential inputs, and the regulated gene's level before firing.
Validity of these data is specified separately by `ValidTransition`. -/
structure LocalTransition {n : ℕ} (f : Regulation n) where
  gene : Fin n
  input : {j // j ∈ regulators f gene} → Bool
  before : Bool

noncomputable def inputState {n : ℕ} (f : Regulation n) (t : LocalTransition f) :
    State n := by
  classical
  exact fun j => if h : j ∈ regulators f t.gene then t.input ⟨j, h⟩ else false

noncomputable def transitionOutput {n : ℕ} (f : Regulation n)
    (t : LocalTransition f) : Bool :=
  f t.gene (inputState f t)

/-- Only changes produce transitions. A self-regulator reads the gene's pre-firing level. -/
def ValidTransition {n : ℕ} (f : Regulation n) (t : LocalTransition f) : Prop :=
  transitionOutput f t ≠ t.before ∧
    ∀ h : t.gene ∈ regulators f t.gene, t.input ⟨t.gene, h⟩ = t.before

/-- The preset of local transition `t` for regulation `f` has one token on the regulated
gene's place at its level before firing, one on each other essential input's place at
its level in the transition's context, and none elsewhere. The regulated gene counts
once even when it regulates itself. -/
noncomputable def preset {n : ℕ} (f : Regulation n) (t : LocalTransition f) :
    Marking n := by
  classical
  exact fun p =>
    if p.1 = t.gene then if p.2 = t.before then 1 else 0
    else if h : p.1 ∈ regulators f t.gene then
      if p.2 = t.input ⟨p.1, h⟩ then 1 else 0
    else 0

noncomputable def postset {n : ℕ} (f : Regulation n) (t : LocalTransition f) :
    Marking n := by
  classical
  exact fun p =>
    if p.1 = t.gene then if p.2 = transitionOutput f t then 1 else 0
    else if h : p.1 ∈ regulators f t.gene then
      if p.2 = t.input ⟨p.1, h⟩ then 1 else 0
    else 0

/-- Local transition `t` for regulation `f` fires from marking `m` to `m'` under
perturbation `P` exactly when `ValidTransition f t` holds, every place in its postset
agrees with any level fixed for that gene by `P`, and `m` supplies at least the preset
tokens at every place. The resulting marking `m'` subtracts the preset from `m` and
adds the postset place by place. -/
def Fires {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (t : LocalTransition f) (m m' : Marking n) : Prop :=
  ValidTransition f t ∧
    (∀ p b, P p.1 = some b → postset f t p = 1 → p.2 = b) ∧
    (∀ p, preset f t p ≤ m p) ∧
    m' = fun p => m p - preset f t p + postset f t p

def petriStep {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (m m' : Marking n) : Prop :=
  ∃ t, Fires f P t m m'

private theorem overwrite_consistent {n : ℕ} (P : Perturbation n) (a : State n) :
    Consistent P (overwrite P a) := by
  intro i b h
  simp [overwrite, h]

private theorem initial_consistent {n : ℕ} (P : Perturbation n)
    (A : Finset (State n)) (a : State n) (ha : a ∈ perturbedInitial P A) :
    Consistent P a := by
  classical
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
  exact overwrite_consistent P b

private theorem update_consistent {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (a : State n) (ha : Consistent P a) (i : Fin n) :
    Consistent P (updateGene (perturbedRegulation f P) a i) := by
  intro j b hj
  by_cases h : j = i
  · subst j
    simp [updateGene, perturbedRegulation, hj]
  · simpa [updateGene, Function.update_of_ne h] using ha j b hj

private theorem dynamics_step {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (a b : State n) (ha : Consistent P a)
    (h : (stateGraph (perturbedRegulation f P)).Adj a b) :
    Consistent P b ∧ Relation.ReflTransGen (perturbedGraph f P).Adj a b := by
  obtain ⟨i, rfl⟩ := h
  refine ⟨update_consistent f P a ha i, ?_⟩
  cases hi : P i with
  | none =>
    apply Relation.ReflTransGen.single
    refine ⟨⟨i, ?_⟩, update_consistent f P a ha i⟩
    simp [updateGene, perturbedRegulation, hi]
  | some v =>
    have hv := ha i v hi
    have heq : updateGene (perturbedRegulation f P) a i = a := by
      simp [updateGene, perturbedRegulation, hi, ← hv]
    rw [heq]

private theorem filtered_step {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (a b : State n) (h : (perturbedGraph f P).Adj a b) :
    (stateGraph (perturbedRegulation f P)).Adj a b := by
  obtain ⟨⟨i, rfl⟩, hb⟩ := h
  refine ⟨i, ?_⟩
  cases hi : P i with
  | none => simp [updateGene, perturbedRegulation, hi]
  | some v =>
    have hv := hb i v hi
    simp only [updateGene, Function.update_self] at hv
    simp [updateGene, perturbedRegulation, hi, hv]

private theorem dynamics_reachability {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (A : Finset (State n)) (a b : State n) (ha : a ∈ perturbedInitial P A) :
    Relation.ReflTransGen (stateGraph (perturbedRegulation f P)).Adj a b ↔
      Relation.ReflTransGen (perturbedGraph f P).Adj a b := by
  constructor
  · intro h
    have h' : Consistent P b ∧ Relation.ReflTransGen (perturbedGraph f P).Adj a b := by
      induction h with
      | refl => exact ⟨initial_consistent P A a ha, .refl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨hc, hstep⟩ := dynamics_step f P b c ih.1 hbc
        exact ⟨hc, ih.2.trans hstep⟩
    exact h'.2
  · intro h
    exact Relation.ReflTransGen.mono (fun _ _ hab => filtered_step f P _ _ hab) _ _ h

private theorem trajectory_reachable {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (A : Finset (State n)) (t : ℕ) (path : ℕ → State n)
    (h : Trajectory f P A t path) (i : ℕ) (hi : i ≤ t) :
    Relation.ReflTransGen (stateGraph (perturbedRegulation f P)).Adj (path 0) (path i) := by
  induction i with
  | zero => exact .refl
  | succ i ih => exact (ih (Nat.le_of_succ_le hi)).tail (h.2 i (Nat.lt_of_succ_le hi))

private theorem reachable_trajectory {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (A : Finset (State n)) (a b : State n) (ha : a ∈ perturbedInitial P A)
    (h : Relation.ReflTransGen (stateGraph (perturbedRegulation f P)).Adj a b) :
    ∃ t path, Trajectory f P A t path ∧ path t = b := by
  induction h with
  | refl => exact ⟨0, fun _ => a, ⟨ha, by simp⟩, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨t, path, hp, hb⟩ := ih
    let path' := fun j => if j ≤ t then path j else c
    refine ⟨t + 1, path', ⟨?_, ?_⟩, ?_⟩
    · simpa [path'] using hp.1
    · intro j hj
      by_cases hlt : j < t
      · simpa [path', Nat.le_of_lt hlt, Nat.succ_le_of_lt hlt] using hp.2 j hlt
      · have heq : j = t := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_gt hlt)
        subst j
        simpa [path', hb, Nat.not_succ_le_self] using hbc
    · simp [path']

private theorem enforces_iff {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (A B : Finset (State n)) :
    Enforces f P A B ↔ ¬ TargetReachable f P A (targetStates B .enforce) := by
  classical
  constructor
  · intro h ⟨a, ha, b, hb, hab⟩
    obtain ⟨t, path, hp, heq⟩ := reachable_trajectory f P A a b ha
      ((dynamics_reachability f P A a b ha).mpr hab)
    have hB : b ∈ B := heq ▸ h t path hp t (Nat.le_refl t)
    exact (Finset.mem_sdiff.mp hb).2 hB
  · intro h t path hp i hi
    by_contra hB
    apply h
    exact ⟨path 0, hp.1, path i, by simp [targetStates, hB],
      (dynamics_reachability f P A _ _ hp.1).mp (trajectory_reachable f P A t path hp i hi)⟩

private theorem avoids_iff {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (A B : Finset (State n)) : Avoids f P A B ↔ ¬ TargetReachable f P A B := by
  constructor
  · intro h ⟨a, ha, b, hb, hab⟩
    obtain ⟨t, path, hp, heq⟩ := reachable_trajectory f P A a b ha
      ((dynamics_reachability f P A a b ha).mpr hab)
    exact h t path hp t (Nat.le_refl t) (heq.symm ▸ hb)
  · intro h t path hp i hi hb
    exact h ⟨path 0, hp.1, path i, hb,
      (dynamics_reachability f P A _ _ hp.1).mp (trajectory_reachable f P A t path hp i hi)⟩

private theorem regulation_update {n : ℕ} (f : Regulation n) (i j : Fin n)
    (hj : j ∉ regulators f i) (a : State n) (b : Bool) :
    f i (Function.update a j b) = f i a := by
  classical
  have hj' : ∀ a, f i (Function.update a j (!(a j))) = f i a := by
    simpa [regulators] using hj
  by_cases h : b = a j
  · simp [h]
  · have hb : b = !(a j) := by cases b <;> cases hv : a j <;> simp_all
    simpa [hb] using hj' a

private theorem regulation_agrees {n : ℕ} (f : Regulation n) (i : Fin n)
    (s : Finset (Fin n)) (a b : State n)
    (hreg : ∀ j ∈ regulators f i, a j = b j) (hout : ∀ j ∉ s, a j = b j) :
    f i a = f i b := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => exact congrArg (f i) (funext fun j => hout j (by simp))
  | @insert j s hj ih =>
    have hstep : f i a = f i (Function.update a j (b j)) := by
      by_cases hr : j ∈ regulators f i
      · simp [← hreg j hr]
      · exact (regulation_update f i j hr a (b j)).symm
    refine hstep.trans (ih (Function.update a j (b j)) ?_ ?_)
    · intro k hk
      by_cases hkj : k = j
      · subst k; simp
      · simpa [Function.update_of_ne hkj] using hreg k hk
    · intro k hk
      by_cases hkj : k = j
      · subst k; simp
      · simpa [Function.update_of_ne hkj] using hout k (by simp [hk, hkj])

private theorem regulation_depends {n : ℕ} (f : Regulation n) (i : Fin n) :
    DependsOn (f i) (regulators f i : Set (Fin n)) := by
  classical
  intro a b hab
  exact regulation_agrees f i Finset.univ a b hab (by simp)

private theorem perturbationSize_cons (n : ℕ) (b : Option Bool) (P : Perturbation n) :
    perturbationSize (Fin.cases b P) =
      (if b.isSome then 1 else 0) + perturbationSize P := by
  classical
  simp only [perturbationSize, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  rfl

private theorem perturbation_cons_injective {n : ℕ} (b c : Option Bool)
    (P Q : Perturbation n) : (Fin.cases b P : Perturbation (n + 1)) =
      Fin.cases c Q ↔ b = c ∧ P = Q := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0,
      funext fun i => by simpa using congrFun h i.succ⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem mem_candidates (n i : ℕ) (P : Perturbation n) :
    P ∈ candidates n i ↔ perturbationSize P = i := by
  induction n generalizing i with
  | zero => cases i <;> simp [candidates, perturbationSize, funext_iff]
  | succ n ih =>
    have hP : Fin.cases (P 0) (fun j => P j.succ) = P := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    rw [← hP]
    cases h : P 0 with
    | none =>
      cases i <;>
        simp [candidates, List.mem_flatMap, perturbation_cons_injective, ih,
          perturbationSize_cons]
    | some b =>
      cases b <;> cases i <;>
        simp [candidates, List.mem_flatMap, perturbation_cons_injective, ih,
          perturbationSize_cons] <;> omega

private theorem mem_orderedCandidates (n k : ℕ) (P : Perturbation n) :
    P ∈ orderedCandidates n k ↔ perturbationSize P ≤ k := by
  have hsize : perturbationSize P ≤ n := by
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  simp only [orderedCandidates, List.mem_flatMap, List.mem_range, mem_candidates]
  constructor
  · rintro ⟨i, hi, heq⟩
    subst i
    exact (Nat.le_of_lt_succ hi).trans (min_le_left _ _)
  · intro h
    exact ⟨perturbationSize P, Nat.lt_succ_of_le (le_min h hsize), rfl⟩

private theorem fixed_embeddings_disjoint {n : ℕ} (P Q : Perturbation n) (h : P ≠ Q) :
    List.Disjoint ([Fin.cases (some false) P, Fin.cases (some true) P] :
      List (Perturbation (n + 1))) [Fin.cases (some false) Q, Fin.cases (some true) Q] := by
  intro x hx hx'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [perturbation_cons_injective, h] at hx'

private theorem candidates_nodup (n i : ℕ) : (candidates n i).Nodup := by
  induction n generalizing i with
  | zero => cases i <;> simp [candidates]
  | succ n ih =>
    have hmap (b : Option Bool) (i : ℕ) :
        ((candidates n i).map (fun P => (Fin.cases b P : Perturbation (n + 1)))).Nodup := by
      apply (ih i).map
      intro P Q h
      exact (perturbation_cons_injective b b P Q).mp h |>.2
    cases i with
    | zero => simpa [candidates] using hmap none 0
    | succ i =>
      simp only [candidates]
      apply List.nodup_append.mpr
      refine ⟨hmap none (i + 1), ?_, ?_⟩
      · apply List.nodup_flatMap.mpr
        refine ⟨?_, ?_⟩
        · intro P hP
          simp [perturbation_cons_injective]
        · exact (List.nodup_iff_pairwise_ne.mp (ih i)).imp
            (fun h => fixed_embeddings_disjoint _ _ h)
      · intro a ha b hb heq
        subst b
        obtain ⟨P, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨Q, _, hQ⟩ := List.mem_flatMap.mp hb
        simp [perturbation_cons_injective] at hQ

private theorem orderedCandidates_nodup (n k : ℕ) : (orderedCandidates n k).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => candidates_nodup n i, ?_⟩
  apply List.pairwise_lt_range.imp
  intro i j hij P hP hQ
  have hi := (mem_candidates n i P).mp hP
  have hj := (mem_candidates n j P).mp hQ
  exact (Nat.ne_of_lt hij) (hi.symm.trans hj)

private theorem orderedCandidates_pairwise (n k : ℕ) :
    (orderedCandidates n k).Pairwise (fun P Q => perturbationSize P ≤ perturbationSize Q) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i hi
    apply List.pairwise_of_forall_mem_list
    intro P hP Q hQ
    rw [(mem_candidates n i P).mp hP, (mem_candidates n i Q).mp hQ]
  · apply List.pairwise_le_range.imp
    intro i j hij P hP Q hQ
    simpa only [(mem_candidates n i P).mp hP, (mem_candidates n j Q).mp hQ] using hij

private theorem candidates_length (n i : ℕ) :
    (candidates n i).length = n.choose i * 2 ^ i := by
  induction n generalizing i with
  | zero => cases i <;> simp [candidates]
  | succ n ih =>
    cases i with
    | zero => simp [candidates, ih]
    | succ i =>
      simp [candidates, List.length_flatMap, List.sum_replicate, ih,
        Nat.choose_succ_succ, Nat.pow_succ, Nat.add_mul, Nat.mul_comm,
        Nat.mul_left_comm, Nat.add_comm]

private theorem successful_iff {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (A B : Finset (State n)) (goal : Goal) :
    Successful f P A B goal ↔ ¬ TargetReachable f P A (targetStates B goal) := by
  cases goal with
  | enforce => exact enforces_iff f P A B
  | avoid => simpa [Successful, targetStates] using avoids_iff f P A B

private theorem searchAux_minimal {n : ℕ} (f : Regulation n)
    (L : State n → List (State n)) (A B : Finset (State n)) (goal : Goal)
    (htest : ∀ P, (testPerturbation L P A B goal).1 = false ↔ Successful f P A B goal)
    (Ps : List (Perturbation n))
    (horder : Ps.Pairwise (fun P Q => perturbationSize P ≤ perturbationSize Q)) :
    (searchAux L A B goal Ps).tested.IsPrefix Ps ∧
      match (searchAux L A B goal Ps).result with
      | none => ∀ P ∈ Ps, ¬ Successful f P A B goal
      | some P => P ∈ Ps ∧ Successful f P A B goal ∧
          ∀ Q ∈ Ps, Successful f Q A B goal → perturbationSize P ≤ perturbationSize Q := by
  induction Ps with
  | nil => simp [searchAux]
  | cons P Ps ih =>
    obtain ⟨hpref, hmin⟩ := ih (List.Pairwise.tail horder)
    simp only [searchAux]
    split
    · rename_i hP
      have hnot : ¬ Successful f P A B goal := by
        intro h
        have := (htest P).mpr h
        simp [hP] at this
      obtain ⟨suffix, hsuffix⟩ := hpref
      refine ⟨⟨suffix, by simpa using congrArg (List.cons P) hsuffix⟩, ?_⟩
      cases hr : (searchAux L A B goal Ps).result with
      | none =>
        simp only [hr] at hmin ⊢
        intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact hnot
        · exact hmin Q hQ
      | some Q =>
        simp only [hr] at hmin ⊢
        refine ⟨List.mem_cons_of_mem P hmin.1, hmin.2.1, ?_⟩
        intro R hR hsuccess
        rcases List.mem_cons.mp hR with rfl | hR
        · exact False.elim (hnot hsuccess)
        · exact hmin.2.2 R hR hsuccess
    · rename_i hP
      have hfalse : (testPerturbation L P A B goal).1 = false := by
        cases h : (testPerturbation L P A B goal).1 <;> simp_all
      refine ⟨⟨Ps, rfl⟩, by simp, (htest P).mp hfalse, ?_⟩
      intro Q hQ hsuccess
      rcases List.mem_cons.mp hQ with rfl | hQ
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.mp horder).1 Q hQ

private theorem augmented_reachability {n : ℕ} (f : Regulation n)
    (L : State n → List (State n))
    (hAdj : ∀ a b, b ∈ L a ↔ (stateGraph f).Adj a b)
    (P : Perturbation n) (A T : Finset (State n)) :
    Relation.ReflTransGen (fun a b => b ∈ testAdjacency L P A T a)
      (.inr false) (.inr true) ↔ TargetReachable f P A T := by
  classical
  constructor
  · intro h
    let R : TestVertex n → Prop := fun v => match v with
      | .inr false => True
      | .inr true => TargetReachable f P A T
      | .inl b => ∃ a ∈ perturbedInitial P A,
          Relation.ReflTransGen (perturbedGraph f P).Adj a b
    have hstep : ∀ v w, R v → w ∈ testAdjacency L P A T v → R w := by
      intro v w hv hw
      cases v with
      | inr v =>
        cases v with
        | true => simp [testAdjacency] at hw
        | false =>
          cases w with
          | inr w => simp [testAdjacency] at hw
          | inl b =>
            have hb : b ∈ perturbedInitial P A := by simpa [testAdjacency] using hw
            exact ⟨b, hb, .refl⟩
      | inl v =>
        obtain ⟨a, ha, hav⟩ := hv
        cases w with
        | inl b =>
          have hb : b ∈ L v ∧ Consistent P b := by simpa [testAdjacency] using hw
          exact ⟨a, ha, hav.tail ⟨(hAdj v b).mp hb.1, hb.2⟩⟩
        | inr w =>
          cases w with
          | false => simp [testAdjacency] at hw
          | true =>
            have hv : v ∈ T := by simpa [testAdjacency] using hw
            exact ⟨a, ha, v, hv, hav⟩
    have hR : ∀ v, Relation.ReflTransGen (fun a b => b ∈ testAdjacency L P A T a)
        (.inr false) v → R v := by
      intro v hv
      induction hv with
      | refl => trivial
      | @tail v w _ hvw ih => exact hstep v w ih hvw
    exact hR _ h
  · rintro ⟨a, ha, b, hb, hab⟩
    have hstart : Relation.ReflTransGen (fun a b => b ∈ testAdjacency L P A T a)
        (.inr false) (.inl a) := by
      apply Relation.ReflTransGen.single
      simpa [testAdjacency] using ha
    have hstates : Relation.ReflTransGen (fun a b => b ∈ testAdjacency L P A T a)
        (.inl a) (.inl b) := by
      clear hb
      induction hab with
      | refl => exact .refl
      | @tail b c _ hbc ih =>
        apply ih.tail
        simpa [testAdjacency] using And.intro ((hAdj b c).mpr hbc.1) hbc.2
    apply (hstart.trans hstates).tail
    simp [testAdjacency, hb]

private theorem augmented_nodup {n : ℕ} (L : State n → List (State n))
    (hL : ∀ a, (L a).Nodup) (P : Perturbation n) (A T : Finset (State n))
    (v : TestVertex n) : (testAdjacency L P A T v).Nodup := by
  classical
  cases v with
  | inr b =>
    cases b with
    | false =>
      simpa only [testAdjacency] using (Finset.nodup_toList (perturbedInitial P A)).map
        (fun _ _ h => Sum.inl.inj h)
    | true => simp [testAdjacency]
  | inl a =>
    simp only [testAdjacency]
    apply List.nodup_append.mpr
    refine ⟨((hL a).filter _).map (fun _ _ h => Sum.inl.inj h), ?_, ?_⟩
    · split <;> simp
    · intro x hx y hy heq
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      subst y
      split at hy <;> simp at hy

private theorem bfsAux_seen {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → List V) (fuel : ℕ) (seen : Finset V) (front rear : List V) :
    seen ⊆ (bfsAux adj fuel seen front rear).1 := by
  induction fuel generalizing seen front rear with
  | zero => exact fun _ h => h
  | succ fuel ih =>
    cases front with
    | nil => simp only [bfsAux]; split <;> simp_all
    | cons v front => exact Finset.subset_union_left.trans (ih _ _ _)

private theorem bfsAux_closed {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → List V) (hnodup : ∀ v, (adj v).Nodup) (fuel : ℕ) (seen : Finset V)
    (front rear : List V)
    (hbudget : 2 * (Fintype.card V - seen.card) + 2 * (front.length + rear.length) +
      (if front.isEmpty then 1 else 0) ≤ fuel)
    (hqueue : ∀ v ∈ front ++ rear, v ∈ seen)
    (hinv : ∀ v ∈ seen, v ∈ front ++ rear ∨ ∀ w ∈ adj v, w ∈ seen) :
    ∀ v ∈ (bfsAux adj fuel seen front rear).1,
      ∀ w ∈ adj v, w ∈ (bfsAux adj fuel seen front rear).1 := by
  induction fuel generalizing seen front rear with
  | zero => cases front <;> simp at hbudget
  | succ fuel ih =>
    cases front with
    | nil =>
      simp only [bfsAux]
      split
      · rename_i hr
        have hre : rear = [] := List.isEmpty_iff.mp hr
        subst rear
        intro v hv
        exact (hinv v hv).resolve_left (by simp)
      · rename_i hr
        apply ih
        · have hrev : rear.reverse.isEmpty = false := by
            simpa using Bool.eq_false_iff.mpr hr
          simp [hrev]
          simp at hbudget
          omega
        · simpa using hqueue
        · simpa using hinv
    | cons v front =>
      let fresh := (adj v).filter (fun w => w ∉ seen)
      have hdisjoint : Disjoint seen fresh.toFinset := by
        apply Finset.disjoint_left.mpr
        intro w hw hw'
        exact (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hw')).2) hw
      have hcard : (seen ∪ fresh.toFinset).card = seen.card + fresh.length := by
        rw [Finset.card_union_of_disjoint hdisjoint,
          List.toFinset_card_of_nodup ((hnodup v).filter _)]
      have hbound := Finset.card_le_univ (seen ∪ fresh.toFinset)
      have hsbound := Finset.card_le_univ seen
      have hfull : ∀ w ∈ adj v, w ∈ seen ∪ fresh.toFinset := by
        intro w hw
        by_cases hs : w ∈ seen
        · exact Finset.mem_union_left _ hs
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
            (List.mem_filter.mpr ⟨hw, by simpa using hs⟩))
      simp only [bfsAux]
      apply ih
      · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hbudget
        simp only [List.length_append, List.length_reverse]
        rw [hcard] at hbound ⊢
        dsimp [fresh] at hbound ⊢
        have hbit : (if front.isEmpty then 1 else 0) ≤ 1 := by split <;> omega
        omega
      · intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact Finset.mem_union_left _ (hqueue w (by simp [hw]))
        · rcases List.mem_append.mp hw with hw | hw
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_reverse.mp hw))
          · exact Finset.mem_union_left _ (hqueue w (by simp [hw]))
      · intro w hw
        rcases Finset.mem_union.mp hw with hw | hw
        · rcases hinv w hw with hpending | hclosed
          · rcases List.mem_append.mp hpending with hfront | hrear
            · rcases List.mem_cons.mp hfront with rfl | hfront
              · exact Or.inr hfull
              · exact Or.inl (by simp [hfront])
            · exact Or.inl (by simp [hrear])
          · exact Or.inr fun z hz => Finset.mem_union_left _ (hclosed z hz)
        · apply Or.inl
          apply List.mem_append.mpr
          right
          apply List.mem_append.mpr
          left
          exact List.mem_reverse.mpr (List.mem_toFinset.mp hw)

private theorem bfs_complete {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → List V) (hnodup : ∀ v, (adj v).Nodup) (source sink : V)
    (h : Relation.ReflTransGen (fun a b => b ∈ adj a) source sink) :
    (bfs adj source sink).1 = true := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨source⟩
  have hclosed := bfsAux_closed adj hnodup (2 * Fintype.card V + 1) {source} [source] []
    (by simp; omega) (by simp) (by simp)
  have hstart : source ∈ (bfsAux adj (2 * Fintype.card V + 1) {source} [source] []).1 :=
    bfsAux_seen adj _ {source} [source] [] (by simp)
  have hseen : sink ∈ (bfsAux adj (2 * Fintype.card V + 1) {source} [source] []).1 := by
    induction h with
    | refl => exact hstart
    | @tail a b _ hab ih => exact hclosed a ih b hab
  exact decide_eq_true hseen

private def bfsBudget {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → List V) (seen : Finset V) (front rear : List V) : ℕ :=
  7 * (Fintype.card V - seen.card) + 4 * front.length + 5 * rear.length +
    (if front.isEmpty then 1 else 0) +
    (∑ v ∈ Finset.univ \ seen, (adj v).length) +
    (front.map fun v => (adj v).length).sum + (rear.map fun v => (adj v).length).sum

private theorem bfsAux_cost {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → List V) (hnodup : ∀ v, (adj v).Nodup) (fuel : ℕ) (seen : Finset V)
    (front rear : List V) (hqueue : ∀ v ∈ front ++ rear, v ∈ seen) :
    (bfsAux adj fuel seen front rear).2 ≤ bfsBudget adj seen front rear := by
  induction fuel generalizing seen front rear with
  | zero => simp [bfsAux]
  | succ fuel ih =>
    cases front with
    | nil =>
      simp only [bfsAux]
      split
      · exact Nat.zero_le _
      · rename_i hr
        have hi := ih seen rear.reverse [] (by simpa using hqueue)
        have hrev : rear.reverse.isEmpty = false := by simpa using Bool.eq_false_iff.mpr hr
        simp [bfsBudget, hrev] at hi ⊢
        omega
    | cons v front =>
      let fresh := (adj v).filter (fun w => w ∉ seen)
      have hn : fresh.Nodup := (hnodup v).filter _
      have hd : Disjoint seen fresh.toFinset := by
        apply Finset.disjoint_left.mpr
        intro w hw hw'
        exact (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hw')).2) hw
      have hc : (seen ∪ fresh.toFinset).card = seen.card + fresh.length := by
        rw [Finset.card_union_of_disjoint hd, List.toFinset_card_of_nodup hn]
      have hb := Finset.card_le_univ (seen ∪ fresh.toFinset)
      have hseen := Finset.card_le_univ seen
      have hf : fresh.toFinset ⊆ Finset.univ \ seen := by
        intro w hw
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hw)).2
      have hs : Finset.univ \ seen =
          (Finset.univ \ (seen ∪ fresh.toFinset)) ∪ fresh.toFinset := by
        ext w
        have hh := hf (x := w)
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union] at hh ⊢
        tauto
      have hsd : Disjoint (Finset.univ \ (seen ∪ fresh.toFinset)) fresh.toFinset := by
        apply Finset.disjoint_left.mpr
        intro w hw hw'
        exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ hw')
      have hsum : (∑ w ∈ Finset.univ \ (seen ∪ fresh.toFinset), (adj w).length) +
          (fresh.map fun w => (adj w).length).sum =
          ∑ w ∈ Finset.univ \ seen, (adj w).length := by
        conv_rhs => rw [hs, Finset.sum_union hsd]
        rw [← List.sum_toFinset _ hn]
      have hq : ∀ w ∈ front ++ (fresh.reverse ++ rear), w ∈ seen ∪ fresh.toFinset := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact Finset.mem_union_left _ (hqueue w (by simp [hw]))
        · rcases List.mem_append.mp hw with hw | hw
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_reverse.mp hw))
          · exact Finset.mem_union_left _ (hqueue w (by simp [hw]))
      have hi := ih (seen ∪ fresh.toFinset) front (fresh.reverse ++ rear) hq
      simp only [bfsAux]
      change (bfsAux adj fuel (seen ∪ fresh.toFinset) front (fresh.reverse ++ rear)).2 +
        1 + (adj v).length + 2 * fresh.length ≤ bfsBudget adj seen (v :: front) rear
      simp only [bfsBudget, List.length_append, List.length_reverse, List.isEmpty_iff,
        List.map_append, List.map_reverse, List.sum_append, List.sum_reverse, List.length_cons,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, add_zero, List.map_cons,
        List.sum_cons] at hi ⊢
      rw [hc] at hb hi
      have hbit : (if front = [] then 1 else 0) ≤ 1 := by split <;> omega
      omega

private theorem bfs_cost {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → List V) (hnodup : ∀ v, (adj v).Nodup) (source sink : V) :
    (bfs adj source sink).2 ≤ 7 * Fintype.card V + ∑ v : V, (adj v).length := by
  have hi := bfsAux_cost adj hnodup (2 * Fintype.card V + 1) {source} [source] [] (by simp)
  have hd : Disjoint (Finset.univ \ ({source} : Finset V)) {source} := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact (Finset.mem_sdiff.mp hv).2 hv'
  have hr : (Finset.univ : Finset V) = (Finset.univ \ {source}) ∪ {source} := by
    ext v
    simp
  have hsum : (∑ v ∈ Finset.univ \ {source}, (adj v).length) + (adj source).length =
      ∑ v : V, (adj v).length := by
    conv_rhs => rw [hr, Finset.sum_union hd]
    simp
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨source⟩
  simp only [bfsBudget, Finset.card_singleton, List.length_cons, List.length_nil, zero_add,
    mul_one, mul_zero, add_zero, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hi
  change (bfsAux adj (2 * Fintype.card V + 1) {source} [source] []).2 ≤ _
  omega

private theorem augmented_degree {n : ℕ} (L : State n → List (State n))
    (P : Perturbation n) (A T : Finset (State n)) :
    (∑ v : TestVertex n, (testAdjacency L P A T v).length) ≤
      (∑ a : State n, (L a).length) + 2 * Fintype.card (State n) := by
  classical
  have hstate : ∀ a, (testAdjacency L P A T (.inl a)).length ≤ (L a).length + 1 := by
    intro a
    have hfilter := List.length_filter_le (fun b => decide (Consistent P b)) (L a)
    simp only [testAdjacency, List.length_append, List.length_map]
    split <;> simp only [List.length_singleton, List.length_nil] <;> omega
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (State n))) => hstate a)
  have hi := Finset.card_le_univ (perturbedInitial P A)
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_bool, testAdjacency, List.length_nil, List.length_map,
    Finset.length_toList, List.length_append, Finset.sum_add_distrib, zero_add]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    Nat.mul_one, testAdjacency, List.length_append, List.length_map] at hsum
  omega

private theorem test_cost {n : ℕ} (L : State n → List (State n))
    (hL : ∀ a, (L a).Nodup) (P : Perturbation n) (A B : Finset (State n)) (goal : Goal) :
    (testPerturbation L P A B goal).2 ≤ 24 * graphSize L := by
  classical
  have h := bfs_cost (testAdjacency L P A (targetStates B goal))
    (augmented_nodup L hL P A (targetStates B goal)) (.inr false) (.inr true)
  have hd := augmented_degree L P A (targetStates B goal)
  have hc : Fintype.card (TestVertex n) = Fintype.card (State n) + 2 := by
    simp [TestVertex]
  have hn : 0 < Fintype.card (State n) := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  rw [hc] at h
  change (testPerturbation L P A B goal).2 ≤ _ at h
  unfold graphSize
  omega

private theorem orderedCandidates_length (n k : ℕ) :
    (orderedCandidates n k).length =
      ∑ i ∈ Finset.range (min k n + 1), n.choose i * 2 ^ i := by
  simp only [orderedCandidates, List.length_flatMap, candidates_length]
  have hr : (List.range (min k n + 1)).toFinset = Finset.range (min k n + 1) := by
    ext i
    simp
  simpa only [hr] using (List.sum_toFinset (fun i => n.choose i * 2 ^ i)
    (l := List.range (min k n + 1)) List.nodup_range).symm

private theorem geometric_bound (r k : ℕ) (hr : 2 ≤ r) :
    (∑ i ∈ Finset.range (k + 1), r ^ i) ≤ 2 * r ^ k := by
  rw [Finset.sum_range_succ]
  have hsum : (∑ i ∈ Finset.range k, r ^ i) ≤ r ^ k - 1 := by
    calc
      (∑ i ∈ Finset.range k, r ^ i) ≤
          ∑ i ∈ Finset.range k, (r ^ (i + 1) - r ^ i) := by
        apply Finset.sum_le_sum
        intro i _
        have h := Nat.mul_le_mul_right (r ^ i) hr
        rw [Nat.pow_succ]
        rw [Nat.mul_comm r] at h
        omega
      _ = r ^ k - 1 := by
        simpa using Finset.sum_range_tsub ((fun _ _ h => Nat.pow_le_pow_right (by omega : 0 < r) h)) k
  omega

private theorem candidate_count_bound (n k r : ℕ) (hr : 1 ≤ r) (hn : n ≤ r) :
    (orderedCandidates n k).length ≤ 2 * 2 ^ k * r ^ k := by
  rw [orderedCandidates_length]
  calc
    (∑ i ∈ Finset.range (min k n + 1), n.choose i * 2 ^ i) ≤
        ∑ i ∈ Finset.range (min k n + 1), (2 * r) ^ i := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        n.choose i * 2 ^ i ≤ r ^ i * 2 ^ i :=
          Nat.mul_le_mul_right _ ((Nat.choose_le_pow n i).trans (Nat.pow_le_pow_left hn i))
        _ = (2 * r) ^ i := by rw [Nat.mul_pow, Nat.mul_comm]
    _ ≤ ∑ i ∈ Finset.range (k + 1), (2 * r) ^ i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ ≤ 2 * (2 * r) ^ k := geometric_bound _ k (by omega)
    _ = 2 * 2 ^ k * r ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]

private theorem enumeration_bound (n : ℕ) : (n + 1) ^ 3 ≤ 8 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn : 3 ≤ n
    · have hs : 9 ≤ n * n := Nat.mul_le_mul hn hn
      have hc : 9 * n ≤ n * n * n := Nat.mul_le_mul_right n hs
      have hstep : (n + 2) ^ 3 ≤ 2 * (n + 1) ^ 3 := by nlinarith
      calc
        (n + 1 + 1) ^ 3 = (n + 2) ^ 3 := rfl
        _ ≤ 2 * (n + 1) ^ 3 := hstep
        _ ≤ 2 * (8 * 2 ^ n) := Nat.mul_le_mul_left _ ih
        _ = 8 * 2 ^ (n + 1) := by simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
    · have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide

private theorem searchAux_cost_bound {n : ℕ} (L : State n → List (State n))
    (hL : ∀ a, (L a).Nodup) (A B : Finset (State n)) (goal : Goal)
    (hn : n + 1 ≤ graphSize L) (Ps : List (Perturbation n)) :
    (searchAux L A B goal Ps).cost ≤ 27 * graphSize L * Ps.length := by
  induction Ps with
  | nil => simp [searchAux]
  | cons P Ps ih =>
    have ht := test_cost L hL P A B goal
    have hc : (testPerturbation L P A B goal).2 + graphSize L + n + 1 ≤
        27 * graphSize L := by omega
    simp only [searchAux, List.length_cons, Nat.mul_add, Nat.mul_one]
    split <;> dsimp only <;> omega

private theorem search_cost_bound {n : ℕ} (L : State n → List (State n))
    (hL : ∀ a, (L a).Nodup) (A B : Finset (State n)) (goal : Goal)
    (k r : ℕ) (hr : 1 ≤ r) (hnr : n ≤ r) :
    (search L A B goal k).cost ≤ 86 * graphSize L * (2 ^ k * r ^ k) := by
  have hcard : Fintype.card (State n) = 2 ^ n := by simp [State]
  have hgraph : 2 ^ n ≤ graphSize L := by unfold graphSize; omega
  have hn : n + 1 ≤ graphSize L :=
    (Nat.succ_le_of_lt (show n < 2 ^ n from Nat.lt_two_pow_self)).trans hgraph
  have hc : (n + 1) ^ 3 ≤ 8 * graphSize L :=
    (enumeration_bound n).trans (Nat.mul_le_mul_left _ hgraph)
  have hcount := candidate_count_bound n k r hr hnr
  have hnonempty : 1 ≤ (orderedCandidates n k).length := by
    have hm : (fun _ => none) ∈ orderedCandidates n k :=
      (mem_orderedCandidates n k _).mpr (by simp [perturbationSize])
    cases hps : orderedCandidates n k with
    | nil => simp only [hps, List.not_mem_nil] at hm
    | cons P Ps => simp only [List.length_cons]; omega
  have haux := searchAux_cost_bound L hL A B goal hn (orderedCandidates n k)
  have he := Nat.mul_le_mul_right ((orderedCandidates n k).length + 1) hc
  have htotal : (search L A B goal k).cost ≤
      43 * graphSize L * (orderedCandidates n k).length := by
    change (searchAux L A B goal (orderedCandidates n k)).cost +
      (n + 1) ^ 3 * ((orderedCandidates n k).length + 1) ≤ _
    have hlast : 8 * graphSize L ≤ 8 * graphSize L * (orderedCandidates n k).length :=
      by nlinarith
    nlinarith
  exact htotal.trans (by nlinarith)

private theorem bfsAux_sound {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → List V) (source : V) (fuel : ℕ) (seen : Finset V) (front rear : List V)
    (hs : ∀ v ∈ seen, Relation.ReflTransGen (fun a b => b ∈ adj a) source v)
    (hf : ∀ v ∈ front, v ∈ seen) (hr : ∀ v ∈ rear, v ∈ seen) :
    ∀ v ∈ (bfsAux adj fuel seen front rear).1,
      Relation.ReflTransGen (fun a b => b ∈ adj a) source v := by
  induction fuel generalizing seen front rear with
  | zero => exact hs
  | succ fuel ih =>
    cases front with
    | nil =>
      simp only [bfsAux]
      split
      · exact hs
      · apply ih
        · exact hs
        · simpa only [List.mem_reverse] using hr
        · simp
    | cons v front =>
      simp only [bfsAux]
      have hfresh : ∀ w ∈ (adj v).filter (fun w => w ∉ seen),
          Relation.ReflTransGen (fun a b => b ∈ adj a) source w := by
        intro w hw
        exact (hs v (hf v (by simp))).tail (List.mem_filter.mp hw).1
      apply ih
      · intro w hw
        rcases Finset.mem_union.mp hw with hw | hw
        · exact hs w hw
        · exact hfresh w (List.mem_toFinset.mp hw)
      · intro w hw
        exact Finset.mem_union_left _ (hf w (List.mem_cons_of_mem v hw))
      · intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_reverse.mp hw))
        · exact Finset.mem_union_left _ (hr w hw)

private theorem bfs_sound {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → List V) (source sink : V) (h : (bfs adj source sink).1 = true) :
    Relation.ReflTransGen (fun a b => b ∈ adj a) source sink := by
  have hs : ∀ v ∈ ({source} : Finset V),
      Relation.ReflTransGen (fun a b => b ∈ adj a) source v := by
    intro v hv
    obtain rfl := Finset.mem_singleton.mp hv
    exact .refl
  apply bfsAux_sound adj source _ {source} [source] [] hs (by simp) (by simp) sink
  exact of_decide_eq_true h

private theorem firing_state {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (a : State n) (ha : Consistent P a) (t : LocalTransition f) (m : Marking n)
    (h : Fires f P t (encode a) m) :
    ∃ b, (perturbedGraph f P).Adj a b ∧ m = encode b := by
  classical
  obtain ⟨hv, hfixed, hsupply, rfl⟩ := h
  have hbefore : a t.gene = t.before := by
    have hp := hsupply (t.gene, t.before)
    by_contra hn
    simp [preset, encode, hn] at hp
  have hinput : ∀ j (hj : j ∈ regulators f t.gene), a j = t.input ⟨j, hj⟩ := by
    intro j hj
    by_cases heq : j = t.gene
    · subst j
      exact hbefore.trans (hv.2 hj).symm
    · have hp := hsupply (j, t.input ⟨j, hj⟩)
      by_contra hn
      simp [preset, encode, heq, hj, hn] at hp
  have hout : transitionOutput f t = f t.gene a := by
    apply regulation_depends f t.gene
    intro j hj
    change j ∈ regulators f t.gene at hj
    simpa [inputState, hj] using (hinput j hj).symm
  refine ⟨updateGene f a t.gene, ⟨⟨t.gene, rfl⟩, ?_⟩, ?_⟩
  · intro j b hj
    by_cases heq : j = t.gene
    · subst j
      have hp := hfixed (t.gene, transitionOutput f t) b hj (by simp [postset])
      simpa [updateGene, hout] using hp
    · simpa [updateGene, Function.update_of_ne heq] using ha j b hj
  · funext p
    obtain ⟨j, b⟩ := p
    by_cases heq : j = t.gene
    · subst j
      cases hb : a t.gene <;> cases ho : f t.gene a <;> cases b <;>
        simp [encode, preset, postset, updateGene, ← hbefore, hout, hb, ho]
    · by_cases hj : j ∈ regulators f t.gene
      · have hi := hinput j hj
        cases hb : a j <;> cases b <;>
          simp [encode, preset, postset, updateGene, heq, hj, ← hi, hb]
      · simp [encode, preset, postset, updateGene, heq, hj]

private theorem changing_step {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (a : State n) (i : Fin n) (hb : Consistent P (updateGene f a i))
    (hchange : f i a ≠ a i) : petriStep f P (encode a) (encode (updateGene f a i)) := by
  classical
  let t : LocalTransition f := ⟨i, fun j => a j, a i⟩
  have hout : transitionOutput f t = f i a := by
    apply regulation_depends f i
    intro j hj
    change j ∈ regulators f i at hj
    simp [inputState, t, hj]
  refine ⟨t, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ⟨by simpa [t, hout] using hchange, by simp [t]⟩
  · intro p b hp hpost
    obtain ⟨j, c⟩ := p
    by_cases hji : j = i
    · subst j
      have hc : c = f i a := by
        by_contra hn
        simp [postset, t, hout, hn] at hpost
      simpa [updateGene, hc] using hb i b hp
    · have hc : c = a j := by
        by_contra hn
        by_cases hj : j ∈ regulators f i <;>
          simp [postset, t, hji, hj, hn] at hpost
      simpa [updateGene, Function.update_of_ne hji, hc] using hb j b hp
  · intro p
    obtain ⟨j, c⟩ := p
    by_cases hji : j = i
    · subst j; simp [preset, encode, t, eq_comm]
    · by_cases hj : j ∈ regulators f i <;> simp [preset, encode, t, hji, hj, eq_comm]
  · funext p
    obtain ⟨j, c⟩ := p
    by_cases hji : j = i
    · subst j
      cases ha : a i <;> cases hf : f i a <;> cases c <;>
        simp only [encode, preset, postset, updateGene, hout]
        <;> simp [t, ha, hf]
    · by_cases hj : j ∈ regulators f i
      · cases ha : a j <;> cases c <;>
          simp [encode, preset, postset, updateGene, t, hji, hj, ha]
      · simp [encode, preset, postset, updateGene, t, hji, hj]

private theorem graph_to_petri {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (a b : State n) (h : Relation.ReflTransGen (perturbedGraph f P).Adj a b) :
    Relation.ReflTransGen (petriStep f P) (encode a) (encode b) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    obtain ⟨⟨i, rfl⟩, hc⟩ := hbc
    by_cases heq : f i b = b i
    · simpa [updateGene, heq] using ih
    · exact ih.tail (changing_step f P b i hc heq)

private theorem petri_to_graph {n : ℕ} (f : Regulation n) (P : Perturbation n)
    (a : State n) (ha : Consistent P a) (m : Marking n)
    (h : Relation.ReflTransGen (petriStep f P) (encode a) m) :
    ∃ b, Relation.ReflTransGen (perturbedGraph f P).Adj a b ∧
      Consistent P b ∧ m = encode b := by
  induction h with
  | refl => exact ⟨a, .refl, ha, rfl⟩
  | @tail m m' _ hstep ih =>
    obtain ⟨b, hab, hb, rfl⟩ := ih
    obtain ⟨t, ht⟩ := hstep
    obtain ⟨c, hbc, rfl⟩ := firing_state f P b hb t m' ht
    exact ⟨c, hab.tail hbc, hbc.2, rfl⟩

private theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro a b h
  funext i
  have hi := congrFun h (i, a i)
  by_contra hn
  simp [encode, Ne.symm hn] at hi

private theorem encode_complementary {n : ℕ} (a : State n) : Complementary (encode a) := by
  intro i
  cases h : a i <;> simp [encode, h]

private theorem encode_fixed {n : ℕ} (P : Perturbation n) (a : State n)
    (ha : Consistent P a) : FixedMarking P (encode a) := by
  intro i b hi
  simp [encode, ha i b hi]

/-- Minimal perturbations enforcing or avoiding a phenotype in an asynchronous Boolean
regulatory network are found by testing perturbations in increasing size, with one
super-source/super-sink BFS per candidate. Dynamics independently fix activated genes at
`true` and repressed genes at `false`. From overwritten initial states, their reachability
agrees with the original state graph after deleting contradictory edges. When the initial
states lie in the phenotype (`A ⊆ B`, as in the source), enforcement is unreachability of
the phenotype's complement; avoidance is unreachability of the phenotype.
Reachability includes zero steps and trajectories include all finite prefixes.

The uniform bound is `O(2^k n^k (|V| + |E|))` in the adjacency-list unit-cost model above:
states use indexed words, fixed coordinates use bit masks, and visited and target sets use
indexed arrays. It includes enumeration and graph augmentation. The `n^k` bound assumes
at least one gene; the graph-polynomial bound also covers empty networks and budgets above
`n`. For fixed `k`, the cost is polynomial in the explicit graph size, which has `2^n` states.

The complementary-place Petri net has one transition for each changing regulator context.
Transitions read and reproduce only regulator places and move the regulated gene's token.
Fixed places are initially marked, and transitions producing contradictory places are
removed. Ordinary firing reachability gives exactly the same reachable encoded states.

Source: G. Karlebach and R. Shamir, "Minimally perturbing a gene regulatory network to avoid
a disease phenotype: the glioma network as a test case", BMC Systems Biology 4 (2010), 15,
Results, "Algorithm", and Figures 1–3, https://doi.org/10.1186/1752-0509-4-15; PMCID: PMC2851584. -/
public theorem minimalPerturbation_spec :
    ∃ C : ℕ, 0 < C ∧
      ∀ (n : ℕ) (f : Regulation n) (L : State n → List (State n))
        (_hL : ∀ a, (L a).Nodup) (_hAdj : ∀ a b, b ∈ L a ↔ (stateGraph f).Adj a b),
        ∀ A B : Finset (State n),
          Fintype.card (State n) = 2 ^ n ∧
          (∀ P a b, a ∈ perturbedInitial P A →
            (Relation.ReflTransGen (stateGraph (perturbedRegulation f P)).Adj a b ↔
              Relation.ReflTransGen (perturbedGraph f P).Adj a b)) ∧
          (∀ P, (A ⊆ B → (Enforces f P A B ↔
              ¬ TargetReachable f P A (targetStates B .enforce))) ∧
            (Avoids f P A B ↔ ¬ TargetReachable f P A B)) ∧
          (∀ k,
            (orderedCandidates n k).Nodup ∧
            (∀ P, P ∈ orderedCandidates n k ↔ perturbationSize P ≤ k) ∧
            (orderedCandidates n k).Pairwise
              (fun P Q => perturbationSize P ≤ perturbationSize Q) ∧
            (orderedCandidates n k).length =
              ∑ i ∈ Finset.range (min k n + 1), n.choose i * 2 ^ i) ∧
          (∀ P goal,
            ((testPerturbation L P A B goal).1 = true ↔
              TargetReachable f P A (targetStates B goal)) ∧
            (testPerturbation L P A B goal).2 ≤ C * graphSize L) ∧
          (∀ k goal,
            MinimumOrNone f A B goal k (search L A B goal k).result ∧
            (search L A B goal k).tested.IsPrefix (orderedCandidates n k) ∧
            (0 < n → (search L A B goal k).cost ≤ C * (2 ^ k * n ^ k) * graphSize L) ∧
            (search L A B goal k).cost ≤ C * 2 ^ k * graphSize L ^ (k + 1)) ∧
          Fintype.card (Place n) = 2 * n ∧
          (∀ i, DependsOn (f i) (regulators f i : Set (Fin n))) ∧
          (∀ (P : Perturbation n) (a : State n), Complementary (encode (overwrite P a)) ∧
            FixedMarking P (encode (overwrite P a))) ∧
          (∀ P a m, a ∈ perturbedInitial P A →
            Relation.ReflTransGen (petriStep f P) (encode a) m →
              Complementary m ∧ FixedMarking P m) ∧
          (∀ P a m, a ∈ perturbedInitial P A →
            (Relation.ReflTransGen (petriStep f P) (encode a) m ↔
              ∃ b, Relation.ReflTransGen (perturbedGraph f P).Adj a b ∧ m = encode b)) ∧
          (∀ P goal,
            (TargetReachable f P A (targetStates B goal) ↔
              ∃ a ∈ perturbedInitial P A, ∃ b ∈ targetStates B goal,
                Relation.ReflTransGen (petriStep f P) (encode a) (encode b)))
    := by
  classical
  refine ⟨1024, by decide, ?_⟩
  intro n f L hL hAdj A B
  have htest : ∀ P goal, (testPerturbation L P A B goal).1 = true ↔
      TargetReachable f P A (targetStates B goal) := by
    intro P goal
    constructor
    · intro h
      apply (augmented_reachability f L hAdj P A (targetStates B goal)).mp
      exact bfs_sound (testAdjacency L P A (targetStates B goal)) _ _ h
    · intro h
      apply bfs_complete (testAdjacency L P A (targetStates B goal))
        (augmented_nodup L hL P A (targetStates B goal))
      exact (augmented_reachability f L hAdj P A (targetStates B goal)).mpr h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [State]
  · intro P a b ha
    exact dynamics_reachability f P A a b ha
  · intro P
    exact ⟨fun _ => enforces_iff f P A B, avoids_iff f P A B⟩
  · intro k
    refine ⟨orderedCandidates_nodup n k, mem_orderedCandidates n k,
      orderedCandidates_pairwise n k, ?_⟩
    exact orderedCandidates_length n k
  · intro P goal
    refine ⟨htest P goal, ?_⟩
    have h := test_cost L hL P A B goal
    omega
  · intro k goal
    have hs : ∀ P, (testPerturbation L P A B goal).1 = false ↔
        Successful f P A B goal := by
      intro P
      rw [Bool.eq_false_iff, ne_eq, htest P goal]
      exact (successful_iff f P A B goal).symm
    obtain ⟨hpref, hmin⟩ := searchAux_minimal f L A B goal hs (orderedCandidates n k)
      (orderedCandidates_pairwise n k)
    refine ⟨?_, hpref, ?_, ?_⟩
    · change MinimumOrNone f A B goal k (searchAux L A B goal (orderedCandidates n k)).result
      cases hr : (searchAux L A B goal (orderedCandidates n k)).result with
      | none =>
        simp only [hr] at hmin
        intro P hk
        exact hmin P ((mem_orderedCandidates n k P).mpr hk)
      | some P =>
        simp only [hr] at hmin
        have hk := (mem_orderedCandidates n k P).mp hmin.1
        refine ⟨hk, hmin.2.1, ?_⟩
        intro Q hQ
        by_cases hQk : perturbationSize Q ≤ k
        · exact hmin.2.2 Q ((mem_orderedCandidates n k Q).mpr hQk) hQ
        · omega
    · intro hn
      have h := search_cost_bound L hL A B goal k n hn (Nat.le_refl n)
      nlinarith
    · have hcard : Fintype.card (State n) = 2 ^ n := by simp [State]
      have hgraph : 2 ^ n ≤ graphSize L := by unfold graphSize; omega
      have hn : n ≤ graphSize L :=
        (Nat.le_of_lt (show n < 2 ^ n from Nat.lt_two_pow_self)).trans hgraph
      have hpos : 1 ≤ graphSize L := by have := Nat.two_pow_pos n; omega
      have h := search_cost_bound L hL A B goal k (graphSize L) hpos hn
      simp only [Nat.pow_succ]
      nlinarith
  · simp [Place, Fintype.card_prod, Nat.mul_comm]
  · exact regulation_depends f
  · intro P a
    exact ⟨encode_complementary _, encode_fixed P _ (overwrite_consistent P a)⟩
  · intro P a m ha hm
    obtain ⟨b, _, hb, rfl⟩ := petri_to_graph f P a (initial_consistent P A a ha) m hm
    exact ⟨encode_complementary b, encode_fixed P b hb⟩
  · intro P a m ha
    constructor
    · intro h
      obtain ⟨b, hb, _, heq⟩ := petri_to_graph f P a (initial_consistent P A a ha) m h
      exact ⟨b, hb, heq⟩
    · rintro ⟨b, hb, rfl⟩
      exact graph_to_petri f P a b hb
  · intro P goal
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      exact ⟨a, ha, b, hb, graph_to_petri f P a b hab⟩
    · rintro ⟨a, ha, b, hb, hab⟩
      obtain ⟨c, hc, _, heq⟩ := petri_to_graph f P a (initial_consistent P A a ha) _ hab
      have hcb : b = c := encode_injective heq
      exact ⟨a, ha, b, hb, hcb.symm ▸ hc⟩

end WantedExt.Biology.MinimalPhenotypePerturbationWanted
