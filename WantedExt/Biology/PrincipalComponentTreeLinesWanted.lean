/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.PrincipalComponentTreeLinesWanted

/-- A finite part of the common labeled binary tree; empty child slots are allowed. -/
inductive SupportTree (α : Type) where
  | empty
  | node (label : α) (left right : SupportTree α)

def SupportTree.root {α : Type} : SupportTree α → Option α
  | .empty => none
  | .node v _ _ => some v

def SupportTree.postorder {α : Type} : SupportTree α → List α
  | .empty => []
  | .node v l r => l.postorder ++ r.postorder ++ [v]

def SupportTree.nodes {α : Type} [DecidableEq α] (S : SupportTree α) : Finset α :=
  S.postorder.toFinset

def SupportTree.Child {α : Type} (S : SupportTree α) (v w : α) : Prop :=
  match S with
  | .empty => False
  | .node a l r =>
      (v = a ∧ (l.root = some w ∨ r.root = some w)) ∨ l.Child v w ∨ r.Child v w

def IsTree {α : Type} [DecidableEq α] (S : SupportTree α) (t : Finset α) : Prop :=
  t ⊆ S.nodes ∧ (∃ r, S.root = some r ∧ r ∈ t) ∧
    ∀ v w, S.Child v w → w ∈ t → v ∈ t

def support {α : Type} [DecidableEq α] {n : ℕ} (T : Fin n → Finset α) : Finset α :=
  Finset.univ.biUnion T

/-- A path lists the fresh additions in order, omitting the common starting tree. -/
def Admissible {α : Type} [DecidableEq α] (S : SupportTree α)
    (base : Finset α) (p : List α) : Prop :=
  p.Nodup ∧ p.IsChain S.Child ∧ p.toFinset ⊆ S.nodes \ base ∧
    ∀ j ≤ p.length, IsTree S (base ∪ (p.take j).toFinset)

def stages {α : Type} [DecidableEq α] (base : Finset α) (p : List α) :
    Finset (Finset α) :=
  (Finset.range (p.length + 1)).image (fun j => base ∪ (p.take j).toFinset)

/-- Each line independently contributes one stage to the union. -/
def jointStages {α : Type} [DecidableEq α] (base : Finset α) :
    List (List α) → Finset (Finset α)
  | [] => {base}
  | p :: ps => (stages base p).biUnion fun a => (jointStages base ps).image (a ∪ ·)

def distance {α : Type} [DecidableEq α] (s t : Finset α) : ℕ :=
  (s \ t).card + (t \ s).card

/-- Minimum of actual distances to all joint stages; the base itself is always a joint stage. -/
def projectionDistance {α : Type} [DecidableEq α] (base t : Finset α)
    (lines : List (List α)) : ℕ :=
  (jointStages base lines).fold min (distance t base) (distance t)

def objective {α : Type} [DecidableEq α] {n : ℕ} (T : Fin n → Finset α)
    (base : Finset α) (previous : List (List α)) (p : List α) : ℕ :=
  ∑ i, projectionDistance base (T i) (previous ++ [p])

def IsPrincipal {α : Type} [DecidableEq α] {n : ℕ} (S : SupportTree α)
    (T : Fin n → Finset α) (base : Finset α) (previous : List (List α))
    (p : List α) : Prop :=
  Admissible S base p ∧
    IsMinOn (objective T base previous) {q | Admissible S base q} p

def Sequential {α : Type} [DecidableEq α] {n : ℕ} (S : SupportTree α)
    (T : Fin n → Finset α) (base : Finset α) (previous : List (List α)) : Prop :=
  ∀ j : Fin previous.length,
    IsPrincipal S T base (previous.take j.val) previous[j]

def componentWeight {α : Type} [DecidableEq α] {n : ℕ}
    (T : Fin n → Finset α) (previous : List (List α)) (v : α) : ℕ :=
  if v ∈ previous.flatten then 0 else (Finset.univ.filter (fun i => v ∈ T i)).card

def pathWeight {α : Type} [DecidableEq α] (w : α → ℕ) (p : List α) : ℕ :=
  ∑ v ∈ p.toFinset, w v

/-- Unit-cost operations on node tables, machine words, and immutable pointers.
The trace is specification instrumentation, erased when implementing the algorithm. -/
inductive Operation (α : Type) where
  | inspect | readChild | readStart | readWeight | compare | add | cons | pack | select
  | visit (node : α)

structure Work (α : Type) (β : Type) where
  value : β
  trace : List (Operation α)

instance {α : Type} : Monad (Work α) where
  pure x := ⟨x, []⟩
  bind x f := let y := f x.value; ⟨y.value, x.trace ++ y.trace⟩

def operation {α : Type} {β : Type} (op : Operation α) (x : β) : Work α β :=
  ⟨x, [op]⟩

structure ScoredPath (α : Type) where
  score : ℕ
  path : List α

structure ScanResult (α : Type) where
  down : ScoredPath α
  best : ScoredPath α

/-- Children are processed once before their parent. Paths use shared immutable tails.
`inside` and `w` are precomputed tables with constant-time access. -/
def bottomUp {α : Type} (inside : α → Bool) (w : α → ℕ) :
    SupportTree α → Work α (ScanResult α)
  | .empty => do
      let _ ← operation .inspect ()
      pure ⟨⟨0, []⟩, ⟨0, []⟩⟩
  | .node v l r => do
      let _ ← operation .inspect ()
      let _ ← operation .readChild l
      let a ← bottomUp inside w l
      let _ ← operation .readChild r
      let b ← bottomUp inside w r
      let isStart ← operation .readStart (inside v)
      let result : ScanResult α ← if isStart then do
          let leftWins ← operation .compare (decide (b.best.score ≤ a.best.score))
          let best ← operation .select (if leftWins then a.best else b.best)
          operation .pack ⟨⟨0, []⟩, best⟩
        else do
          let weight ← operation .readWeight (w v)
          let leftWins ← operation .compare (decide (b.down.score ≤ a.down.score))
          let tail ← operation .select (if leftWins then a.down else b.down)
          let score ← operation .add (weight + tail.score)
          let path ← operation .cons (v :: tail.path)
          let down ← operation .pack (ScoredPath.mk score path)
          operation .pack ⟨down, down⟩
      operation (.visit v) result

def visited {α : Type} : Operation α → Option α
  | .visit v => some v
  | _ => none

/-- For a nonempty finite indexed dataset of aligned, parent-closed rooted binary trees,
any common starting subtree may be used. At component `k ≥ 1`, after the previous `k - 1`
sequential distance-minimizing components, principal-component paths are exactly the admissible
support paths maximizing frequency weight, with previously selected nodes given weight zero.
Projection is onto unions of independently selected stages. Ties are permitted, as is an empty
path when no improvement remains.

The displayed bottom-up algorithm returns such a component, visits each support node once in
postorder, and uses at most fourteen unit-cost operations per support node. This is the usual
word/pointer RAM model: weights and start-membership tables are precomputed, word arithmetic
and comparison, table access, record allocation, and linking a shared path tail cost one.
Building the support and initial observation-frequency table is preprocessing; arbitrary-precision
bit costs and the erased trace instrumentation are not part of this bound.

Source: B. Aydın, G. Pataki, H. Wang, E. Bullitt and J. S. Marron,
"A principal component analysis for trees", arXiv:0810.0944 (2008), Section 2.2 and
Section 3, Claims 3.1–3.3, https://doi.org/10.48550/arXiv.0810.0944. -/
public theorem_wanted principalComponent_iff_maximumWeight_and_linearPass
    {α : Type} [DecidableEq α] (n : ℕ) (hn : 0 < n)
    (S : SupportTree α) (hlabels : S.postorder.Nodup)
    (T : Fin n → Finset α) (hsupport : S.nodes = support T)
    (hT : ∀ i, IsTree S (T i)) (base : Finset α) (hbase : IsTree S base)
    (hcommon : ∀ i, base ⊆ T i) (k : ℕ) (hk : 1 ≤ k)
    (previous : List (List α)) (hcount : previous.length = k - 1)
    (hprevious : Sequential S T base previous) :
    (∀ p : List α,
      IsPrincipal S T base previous p ↔
        Admissible S base p ∧
          IsMaxOn (pathWeight (componentWeight T previous)) {q | Admissible S base q} p) ∧
    (∀ (inside : α → Bool) (w : α → ℕ),
      (∀ v ∈ S.nodes, inside v = decide (v ∈ base)) →
      (∀ v ∈ S.nodes, w v = componentWeight T previous v) →
      let run := bottomUp inside w S
      IsPrincipal S T base previous run.value.best.path ∧
        run.value.best.score = pathWeight (componentWeight T previous) run.value.best.path ∧
        run.trace.filterMap visited = S.postorder ∧
        run.trace.length ≤ 14 * (support T).card)

end WantedExt.Biology.PrincipalComponentTreeLinesWanted
