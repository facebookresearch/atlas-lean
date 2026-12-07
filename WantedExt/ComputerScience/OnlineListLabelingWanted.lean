/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

set_option autoImplicit false

namespace OnlineListLabeling

/-- An insertion of a fresh element or a deletion of a present element. -/
inductive Operation (α : Type*) where
  | insert (element : α)
  | delete (element : α)

/-- Sorted storage in `m` slots, with at most `n` elements and gaps permitted. -/
structure Layout (α : Type*) [LinearOrder α] (n m : ℕ) where
  elements : Finset α
  capacity : elements.card ≤ n
  position : elements ↪o Fin m

/-- The set after an operation, without imposing legality. -/
def update {α : Type*} [LinearOrder α] (s : Finset α) : Operation α → Finset α
  | .insert x => insert x s
  | .delete x => s.erase x

/-- The set obtained from the empty set after an operation prefix. -/
def contents {α : Type*} [LinearOrder α] (ops : List (Operation α)) : Finset α :=
  ops.foldl update ∅

/-- Every insertion is fresh, every deletion is present, and every prefix respects capacity. -/
def Legal {α : Type*} [LinearOrder α] (n : ℕ) (ops : List (Operation α)) : Prop :=
  ∀ i : Fin ops.length,
    (match ops[i] with
      | .insert x => x ∉ contents (ops.take i)
      | .delete x => x ∈ contents (ops.take i)) ∧
    (contents (ops.take (i + 1))).card ≤ n

/-- Operation kinds and one-based ranks in the current set; no universe values are retained. -/
def rankHistory {α : Type*} [LinearOrder α] (ops : List (Operation α)) :
    List (Operation ℕ) :=
  ops.zipIdx.map fun (op, i) =>
    let rank := fun x => ((contents (ops.take i)).filter fun y => y < x).card + 1
    match op with
    | .insert x => .insert (rank x)
    | .delete x => .delete (rank x)

/-- Candidate online choices depend on the current prefix and past layouts.
`Admissible` restricts their observable behavior to rank information. -/
def Policy (α : Type*) [LinearOrder α] (n m : ℕ) :=
  List (Operation α) → List (Layout α n m) → PMF (Layout α n m)

/-- The law of layouts after processing the remaining fixed operations. -/
noncomputable def executionFrom {α : Type*} [LinearOrder α] {n m : ℕ}
    (policy : Policy α n m) (seen : List (Operation α))
    (past : List (Layout α n m)) : List (Operation α) → PMF (List (Layout α n m))
  | [] => PMF.pure past
  | op :: remaining => (policy (seen ++ [op]) past).bind fun next =>
      executionFrom policy (seen ++ [op]) (past ++ [next]) remaining

/-- The joint distribution of the list of layouts produced by `policy` on the fixed operation list
`ops`, one layout after each operation, starting with an empty array. -/
noncomputable def executionLaw {α : Type*} [LinearOrder α] {n m : ℕ}
    (policy : Policy α n m) (ops : List (Operation α)) : PMF (List (Layout α n m)) :=
  executionFrom policy [] [] ops

/-- The slot of an element, or `none` when it is absent. -/
def Layout.label {α : Type*} [LinearOrder α] {n m : ℕ}
    (layout : Layout α n m) (x : α) : Option (Fin m) :=
  if h : x ∈ layout.elements then some (layout.position ⟨x, h⟩) else none

/-- Slot assignments in element order, without the elements' values. All entries are present. -/
def Layout.slots {α : Type*} [LinearOrder α] {n m : ℕ}
    (layout : Layout α n m) : List (Option (Fin m)) :=
  (layout.elements.sort (· ≤ ·)).map layout.label

/-- A probability kernel whose inputs contain only operation ranks and past slot assignments. -/
def RankPolicy (m : ℕ) :=
  List (Operation ℕ) → List (List (Option (Fin m))) → PMF (List (Option (Fin m)))

/-- On reachable legal histories, the distribution of the next slot assignment depends only on
the rank history and the past slot assignments, through a single kernel. -/
def OrderOnly {α : Type*} [LinearOrder α] {n m : ℕ} (policy : Policy α n m) : Prop :=
  ∃ choose : RankPolicy m,
    ∀ (seen : List (Operation α)) (op : Operation α), Legal n (seen ++ [op]) →
      ∀ past ∈ (executionLaw policy seen).support,
        PMF.map Layout.slots (policy (seen ++ [op]) past) =
          choose (rankHistory (seen ++ [op])) (past.map Layout.slots)

/-- Every supported online choice on a reachable legal prefix stores exactly its current set,
and the algorithm observes elements only through operation ranks and slot assignments. -/
def Admissible {α : Type*} [LinearOrder α] {n m : ℕ} (policy : Policy α n m) : Prop :=
  (∀ (seen : List (Operation α)) (op : Operation α), Legal n (seen ++ [op]) →
    ∀ past ∈ (executionLaw policy seen).support,
      ∀ next ∈ (policy (seen ++ [op]) past).support,
        next.elements = contents (seen ++ [op])) ∧ OrderOnly policy

/-- Count new placements, moved survivors, and removed elements; `none` denotes the empty
initial array. The inserted or deleted element is charged, and each survivor is charged once. -/
def relabelingCost {α : Type*} [LinearOrder α] {n m : ℕ}
    (before : Option (Layout α n m)) (after : Layout α n m) : ℕ :=
  (after.elements.filter fun x =>
    before.bind (fun layout => layout.label x) ≠ after.label x).card +
      (before.elim ∅ Layout.elements \ after.elements).card

/-- The slot count `m` equals `(1 + ε) n` exactly for the given real `ε ≥ 0`, with no rounding. -/
def SlackRegime (n m : ℕ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ (m : ℝ) = (1 + ε) * (n : ℝ)

/-- Positive constant-order relative slack along an asymptotic family of slot counts. -/
def LinearRegime (slots : ℕ → ℕ) : Prop :=
  ∃ ε : ℕ → ℝ,
    (∀ᶠ n in Filter.atTop, 0 < ε n ∧ (slots n : ℝ) = (1 + ε n) * (n : ℝ)) ∧
      Asymptotics.IsTheta Filter.atTop ε (fun _ => (1 : ℝ))

/-- The admissible algorithms, update cost, oblivious execution law, and parameter regimes. -/
structure Specification (α : Type*) [LinearOrder α] (n m : ℕ) where
  admissible : Policy α n m → Prop
  cost : Option (Layout α n m) → Layout α n m → ℕ
  law : Policy α n m → List (Operation α) → PMF (List (Layout α n m))
  slackRegime : ℝ → Prop
  linearRegime : (ℕ → ℕ) → Prop

/-- **The online list-labeling problem.** For `n ≤ m`, maintain at most `n` elements of a
totally ordered universe in `m` distinct slots in sorted order, allowing gaps. Insertions and
deletions are online, and an update may relocate stored elements. The relabeling cost counts
elements moved, including the element being inserted or deleted. Randomized choices are made
on prefixes of a fixed operation sequence chosen independently by an oblivious adversary.
The linear regime is `m = (1 + Θ(1)) n`, with positive constant-order relative slack;
the general parameterization is the exact equality `m = (1 + ε) n` for nonnegative `ε`.

The model starts empty, inserts fresh elements, and deletes present elements. Elements are
black boxes: admissible policies' distributions of sorted slot assignments factor through a
single kernel receiving only insertion/deletion ranks and past slot assignments. For a current
set of size `k`, insertion ranks lie in `1,…,k+1` and deletion ranks in `1,…,k`. Universe values
serve only to track element identity for storage and costs. This restriction applies to all
reachable legal histories, rather than only to automorphisms of the whole universe.
Costs compare the layouts before and after one operation, charging each moved survivor once
and charging placement or removal. Point-mass choices give deterministic policies.
Integer parameters satisfying the real slack equality are used directly, with no rounding.

Sources: Alon Itai, Alan G. Konheim, and Michael Rodeh, *A Sparse Table Implementation of
Priority Queues*, ICALP (1981); Michael A. Bender, Alex Conway, Martín Farach-Colton,
Hanna Komlós, William Kuszmaul, and Nicole Wein, *Online List Labeling: Breaking the log² n
Barrier*, FOCS (2022), arXiv:2203.02763. The black-box rank model and the convention charging
the inserted or deleted element follow the latter source. -/
def_wanted online_list_labeling_problem (α : Type*) [LinearOrder α] (n m : ℕ)
    (hslots : n ≤ m) :
    { specification : Specification α n m //
      specification.admissible = Admissible ∧
      specification.cost = relabelingCost ∧
      specification.law = executionLaw ∧
      specification.slackRegime = SlackRegime n m ∧
      specification.linearRegime = LinearRegime }

end OnlineListLabeling
