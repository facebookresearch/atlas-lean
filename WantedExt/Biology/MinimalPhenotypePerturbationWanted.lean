/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.AllPairsAttractorControl
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Logic.Relation

/-! # Minimal perturbations enforcing or avoiding a Boolean phenotype -/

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

/-- On `n` Boolean coordinates with regulation `f`, there is an edge from `a` to `b` exactly
when choosing a single coordinate `i` and updating its value to `f i a` produces `b`.
An unchanged coordinate therefore permits a self-loop.

Sources: A. Baudin, S. Paul, C. Su and J. Pang, *Controlling large Boolean networks with
single-step perturbations*, §2, https://doi.org/10.1093/bioinformatics/btz371. -/
def stateGraph {n : ℕ} (f : Regulation n) : Digraph (State n) where
  Adj := BooleanNetworkControl.asyncStep (fun a i => f i a)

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
public theorem_wanted minimalPerturbation_spec :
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

end WantedExt.Biology.MinimalPhenotypePerturbationWanted
