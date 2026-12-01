/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.SessionTypes.Multiparty.RecursiveTypes

/-!
# Multiparty session types: projection of guarded recursive global types

Projection of closed, action-guarded, equi-recursive global types onto participants, for the
synchronous, participant-addressed fragment of `Multiparty.Projection`. This is a
source-qualified specialization of Honda, Yoshida and Carbone, *Multiparty Asynchronous
Session Types*, JACM 63(1), 2016: guarded equi-recursion and plain merging (9:13, 9:22), and
global and local types read as regular trees (Appendix A, 9:46-47).

The projectability predicate is a conservative selection, not the source's printed clause for
recursion. It is stated on the regular tree, with three conditions:
* dormant anchoring: a continuation from which no action of the role is reachable projects
  to `end`, before any merging;
* role-local productivity: the role-silent part below every reachable continuation is
  finite, because the silent rules of `ProjLeaf` are inductive;
* plain merging: every branch of a silent choice projects to one shared local type, compared
  up to regular-tree equality, with no union, subtyping or label dropping.

A principal self-interaction has no rule, so a reachable one makes its principal
unprojectable. The selection rejects some protocols on purpose, for example
`μt.p→s{again:t, exit:r→s:U.end}` for `r`.

Contents:
* participants, `Involved`, `Dormant`, `SilentStep` and `Productive`;
* the reference relation `ProjLeaf`, `Projects`, `Projectable` and `WellFormed`;
* the decision procedures `dormantB`, `productiveB` and `project?` on the binding graph of
  `resolve`, and the instance `decidableWellFormed`;
* agreement with the finite projection of `Multiparty.Projection`.

Project-specific, not from the source: the de Bruijn presentation, the graph algorithms and
the theorem statements. No progress, completeness or maximal-projectability claim is made,
and the source's projection theorem is not claimed verbatim.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SessionTypes

/-! ## Participants -/

mutual
/-- Participants occurring syntactically in a recursive global type; binders and variables
add none. -/
def RecGlobalType.participants {P S L : Type} [DecidableEq P] :
    RecGlobalType P S L → Finset P
  | .end => ∅
  | .msg sender receiver _ next => insert sender (insert receiver next.participants)
  | .choice sender receiver branches =>
    insert sender (insert receiver branches.participants)
  | .mu body => body.participants
  | .var _ => ∅

/-- Participants occurring syntactically in a recursive global branch list. -/
def RecGlobalType.Branches.participants {P S L : Type} [DecidableEq P] :
    RecGlobalType.Branches P S L → Finset P
  | .nil => ∅
  | .cons _ head tail => head.participants ∪ tail.participants
end

/-- Tree-equal closed, guarded, label-valid presentations have the same participants. -/
theorem RecGlobalType.participants_eq_of_treeEq {P S L : Type} [DecidableEq P]
    [DecidableEq L] {G G' : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded)
    (hl : G.LabelsValid) (hc' : G'.Closed) (hg' : G'.Guarded) (hl' : G'.LabelsValid)
    (h : G.TreeEq G') : G.participants = G'.participants := by
  sorry

/-! ## Involvement, dormancy and productivity on the tree -/

/-- The head of `G` is a message or choice with `r` as sender or receiver. -/
def RecGlobalType.Involved {P S L : Type} (r : P) (G : RecGlobalType P S L) : Prop :=
  (∃ q u next, G.hnf = .msg r q u next) ∨ (∃ p u next, G.hnf = .msg p r u next) ∨
    (∃ q branches, G.hnf = RecGlobalType.choice r q branches) ∨
    ∃ p branches, G.hnf = RecGlobalType.choice p r branches

/-- `r` is dormant at `G`: no continuation reachable from `G` involves `r`. Reachability is
existential, along every observation of the regular tree. -/
def RecGlobalType.Dormant {P S L : Type} [DecidableEq L] (r : P)
    (G : RecGlobalType P S L) : Prop :=
  ¬ ∃ G' : RecGlobalType P S L, RecGlobalType.obsLTS.CanReach G G' ∧ G'.Involved r

/-- One step of `G` that is silent for `r`: past a message or into a branch of a choice in
which `r` is neither sender nor receiver. -/
inductive RecGlobalType.SilentStep {P S L : Type} [DecidableEq L] (r : P) :
    RecGlobalType P S L → RecGlobalType P S L → Prop where
  | msg {G next : RecGlobalType P S L} {p q : P} {payload : S} :
    G.hnf = .msg p q payload next → r ≠ p → r ≠ q → RecGlobalType.SilentStep r G next
  | choice {G next : RecGlobalType P S L} {p q : P} {branches : RecGlobalType.Branches P S L}
    {label : L} :
    G.hnf = RecGlobalType.choice p q branches → r ≠ p → r ≠ q → branches.lookup label = some next →
      RecGlobalType.SilentStep r G next

/-- Role-local productivity: no reachable continuation at which `r` is not dormant starts an
infinite path of silent steps through continuations at which `r` is not dormant. -/
def RecGlobalType.Productive {P S L : Type} [DecidableEq L] (r : P)
    (G : RecGlobalType P S L) : Prop :=
  ∀ G' : RecGlobalType P S L, RecGlobalType.obsLTS.CanReach G G' → ¬ G'.Dormant r →
    ¬ ∃ f : Nat → RecGlobalType P S L, f 0 = G' ∧
      ∀ n, ¬ (f n).Dormant r ∧ RecGlobalType.SilentStep r (f n) (f (n + 1))

/-! ## The reference projection relation -/

/-- One layer of projection onto `r`, with continuations related by `R`. The leaf rules
anchor dormant continuations to `end` and project the actions of `r`; the silent rules are
inductive, so the silent part is finite. A silent choice needs every branch to project to the
same local type `T` (plain merging). There is no rule for a principal self-interaction. -/
inductive RecGlobalType.ProjLeaf {P S L : Type} [DecidableEq L]
    (R : RecGlobalType P S L → RecLocalType P S L → Prop) (r : P) :
    RecGlobalType P S L → RecLocalType P S L → Prop where
  | dormant {G : RecGlobalType P S L} {T : RecLocalType P S L} :
    G.Dormant r → T.hnf = .end → RecGlobalType.ProjLeaf R r G T
  | send {G G' : RecGlobalType P S L} {T T' : RecLocalType P S L} {q : P} {u : S} :
    G.hnf = .msg r q u G' → q ≠ r → T.hnf = .send q u T' → R G' T' →
      RecGlobalType.ProjLeaf R r G T
  | recv {G G' : RecGlobalType P S L} {T T' : RecLocalType P S L} {p : P} {u : S} :
    G.hnf = .msg p r u G' → p ≠ r → T.hnf = .recv p u T' → R G' T' →
      RecGlobalType.ProjLeaf R r G T
  | select {G : RecGlobalType P S L} {T : RecLocalType P S L} {q : P}
    {bs : RecGlobalType.Branches P S L} {ts : RecLocalType.Branches P S L} :
    G.hnf = RecGlobalType.choice r q bs → q ≠ r → T.hnf = .select q ts →
      (∀ l, l ∈ bs.labels ↔ l ∈ ts.labels) →
      (∀ l (G_l : RecGlobalType P S L) (T_l : RecLocalType P S L),
        bs.lookup l = some G_l → ts.lookup l = some T_l → R G_l T_l) →
      RecGlobalType.ProjLeaf R r G T
  | branch {G : RecGlobalType P S L} {T : RecLocalType P S L} {p : P}
    {bs : RecGlobalType.Branches P S L} {ts : RecLocalType.Branches P S L} :
    G.hnf = RecGlobalType.choice p r bs → p ≠ r → T.hnf = .branch p ts →
      (∀ l, l ∈ bs.labels ↔ l ∈ ts.labels) →
      (∀ l (G_l : RecGlobalType P S L) (T_l : RecLocalType P S L),
        bs.lookup l = some G_l → ts.lookup l = some T_l → R G_l T_l) →
      RecGlobalType.ProjLeaf R r G T
  | silentMsg {G G' : RecGlobalType P S L} {T : RecLocalType P S L} {p q : P} {u : S} :
    G.hnf = .msg p q u G' → r ≠ p → r ≠ q → ¬ G.Dormant r →
      RecGlobalType.ProjLeaf R r G' T → RecGlobalType.ProjLeaf R r G T
  | silentChoice {G : RecGlobalType P S L} {T : RecLocalType P S L} {p q : P}
    {bs : RecGlobalType.Branches P S L} :
    G.hnf = RecGlobalType.choice p q bs → r ≠ p → r ≠ q → ¬ G.Dormant r → bs ≠ .nil →
      (∀ l (G_l : RecGlobalType P S L), (l, G_l) ∈ bs.entries →
        RecGlobalType.ProjLeaf R r G_l T) →
      RecGlobalType.ProjLeaf R r G T

/-- `T` is a projection of `G` onto `r`: some relation containing `(G, T)` has a projection
layer at each of its pairs (the guarded part is coinductive, the silent part inductive). -/
def RecGlobalType.Projects {P S L : Type} [DecidableEq L] (r : P) (G : RecGlobalType P S L)
    (T : RecLocalType P S L) : Prop :=
  ∃ R : RecGlobalType P S L → RecLocalType P S L → Prop,
    R G T ∧ ∀ G' T', R G' T' → RecGlobalType.ProjLeaf R r G' T'

/-- `G` has a projection onto `r`. -/
def RecGlobalType.Projectable {P S L : Type} [DecidableEq L] (r : P)
    (G : RecGlobalType P S L) : Prop :=
  ∃ T, RecGlobalType.Projects r G T

/-- Well-formed recursive global types: closed, guarded, label-valid, and projectable onto
every participant. -/
def RecGlobalType.WellFormed {P S L : Type} [DecidableEq P] [DecidableEq L]
    (G : RecGlobalType P S L) : Prop :=
  G.Closed ∧ G.Guarded ∧ G.LabelsValid ∧ ∀ r ∈ G.participants, RecGlobalType.Projectable r G

/-! ## Graph computation of projection

All graph computations read nodes through `Graph.head`, so the edges they follow are exactly
the observation edges of `Graph.obsLTS`, which `resolve_adequate` relates to the tree. -/

/-- The nodes of a graph, in order. -/
def RecGlobalType.Graph.nodes {P S L : Type} (graph : RecGlobalType.Graph P S L) :
    List (Fin graph.size) :=
  List.finRange graph.size

/-- Targets of the observation edges of a node other than self-loops: the continuation of a
message, and the continuation that `List.lookup` finds for each label of a choice. -/
def RecGlobalType.Graph.succs {P S L : Type} [DecidableEq L] (graph : RecGlobalType.Graph P S L)
    (position : Fin graph.size) : List (Fin graph.size) :=
  match graph.head position with
  | some (.msg _ _ _ next) => [next]
  | some (RecGlobalType.Node.choice _ _ targets) =>
    targets.filterMap fun entry => List.lookup entry.1 targets
  | _ => []

/-- The largest number of successors a node has under `next`. -/
def RecGlobalType.Graph.maxOut {P S L : Type} (graph : RecGlobalType.Graph P S L)
    (next : Fin graph.size → List (Fin graph.size)) : Nat :=
  graph.nodes.foldl (fun bound position => max bound (next position).length) 0

/-- Worklist closure under `next`: every node popped from the worklist is recorded once and
its successors are pushed; `fuel` bounds the steps. -/
def RecGlobalType.Graph.closure {P S L : Type} (graph : RecGlobalType.Graph P S L)
    (next : Fin graph.size → List (Fin graph.size)) :
    Nat → List (Fin graph.size) → List (Fin graph.size) → List (Fin graph.size)
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, position :: rest, seen =>
    if seen.contains position then graph.closure next fuel rest seen
    else graph.closure next fuel (next position ++ rest) (position :: seen)

/-- The nodes reachable from `start` under `next`. The step bound is derived from the graph
size and the largest out-degree. -/
def RecGlobalType.Graph.reachFrom {P S L : Type} (graph : RecGlobalType.Graph P S L)
    (next : Fin graph.size → List (Fin graph.size)) (start : List (Fin graph.size)) :
    List (Fin graph.size) :=
  graph.closure next (start.length + graph.size * (graph.maxOut next + 1) + 1) start []

/-- The head of a node is a message or choice with `r` as sender or receiver. -/
def RecGlobalType.Graph.involvedB {P S L : Type} [DecidableEq P]
    (graph : RecGlobalType.Graph P S L) (r : P) (position : Fin graph.size) : Bool :=
  match graph.head position with
  | some (.msg p q _ _) => decide (r = p) || decide (r = q)
  | some (RecGlobalType.Node.choice p q _) => decide (r = p) || decide (r = q)
  | _ => false

/-- The head of a node is a message or choice in which `r` is neither sender nor receiver. -/
def RecGlobalType.Graph.silentB {P S L : Type} [DecidableEq P]
    (graph : RecGlobalType.Graph P S L) (r : P) (position : Fin graph.size) : Bool :=
  match graph.head position with
  | some (.msg p q _ _) => !(decide (r = p) || decide (r = q))
  | some (RecGlobalType.Node.choice p q _) => !(decide (r = p) || decide (r = q))
  | _ => false

/-- The head of a node is a message or choice of `r` with itself. -/
def RecGlobalType.Graph.selfB {P S L : Type} [DecidableEq P]
    (graph : RecGlobalType.Graph P S L) (r : P) (position : Fin graph.size) : Bool :=
  match graph.head position with
  | some (.msg p q _ _) => decide (r = p) && decide (r = q)
  | some (RecGlobalType.Node.choice p q _) => decide (r = p) && decide (r = q)
  | _ => false

/-- The nodes from which a node involving `r` is reachable (`r` is not dormant there). -/
def RecGlobalType.Graph.activeNodes {P S L : Type} [DecidableEq P] [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) (r : P) : List (Fin graph.size) :=
  graph.nodes.filter fun position =>
    (graph.reachFrom graph.succs [position]).any (graph.involvedB r)

/-- Silent nodes at which `r` is not dormant, given the list of such nodes `active`. -/
def RecGlobalType.Graph.activeSilentB {P S L : Type} [DecidableEq P]
    (graph : RecGlobalType.Graph P S L) (r : P) (active : List (Fin graph.size))
    (position : Fin graph.size) : Bool :=
  active.contains position && graph.silentB r position

/-- Role-silent edges between nodes at which `r` is not dormant. -/
def RecGlobalType.Graph.silentSuccs {P S L : Type} [DecidableEq P] [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) (r : P) (active : List (Fin graph.size))
    (position : Fin graph.size) : List (Fin graph.size) :=
  if graph.activeSilentB r active position then
    (graph.succs position).filter fun next => active.contains next
  else []

/-- No node reachable from the root at which `r` is not dormant lies on a cycle of
role-silent edges. -/
def RecGlobalType.Graph.productiveB {P S L : Type} [DecidableEq P] [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) (r : P) : Bool :=
  let active := graph.activeNodes r
  (graph.reachFrom graph.succs [graph.root]).all fun position =>
    !graph.activeSilentB r active position ||
      !(graph.reachFrom (graph.silentSuccs r active)
        (graph.silentSuccs r active position)).contains position

/-- Successors followed when collecting the silent leaves of a node: only silent nodes at
which `r` is not dormant are expanded. -/
def RecGlobalType.Graph.leafSuccs {P S L : Type} [DecidableEq P] [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) (r : P) (active : List (Fin graph.size))
    (position : Fin graph.size) : List (Fin graph.size) :=
  if graph.activeSilentB r active position then graph.succs position else []

/-- The leaves of the silent part below a node: the first nodes, along role-silent paths,
that are dormant for `r` or involve `r`. A node that is not silent is its own leaf. -/
def RecGlobalType.Graph.leaves {P S L : Type} [DecidableEq P] [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) (r : P) (active : List (Fin graph.size))
    (position : Fin graph.size) : List (Fin graph.size) :=
  (graph.reachFrom (graph.leafSuccs r active) [position]).filter fun leaf =>
    !graph.activeSilentB r active leaf

/-- The representative leaf of a node. -/
def RecGlobalType.Graph.rep {P S L : Type} [DecidableEq P] [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) (r : P) (active : List (Fin graph.size))
    (position : Fin graph.size) : Fin graph.size :=
  (graph.leaves r active position).headD position

/-- The local node of a leaf for `r`: `end` where `r` is dormant, else the action of `r`;
`none` for a principal self-interaction or a silent node. -/
def RecGlobalType.Graph.localNode {P S L : Type} [DecidableEq P]
    (graph : RecGlobalType.Graph P S L) (r : P) (active : List (Fin graph.size))
    (position : Fin graph.size) : Option (RecLocalType.Node P S L (Fin graph.size)) :=
  if !active.contains position then some .end
  else
    match graph.head position with
    | some (.msg p q u next) =>
      if r = p then (if q = r then none else some (.send q u next))
      else if r = q then some (.recv p u next) else none
    | some (RecGlobalType.Node.choice p q targets) =>
      if r = p then (if q = r then none else some (.select q targets))
      else if r = q then some (.branch p targets) else none
    | _ => none

/-- Head check of two leaves: `none` when their local nodes differ, else the pairs of
representative leaves of their continuations, paired by label. -/
def RecGlobalType.Graph.localPairCheck {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] (graph : RecGlobalType.Graph P S L) (r : P)
    (active : List (Fin graph.size)) (a b : Fin graph.size) :
    Option (List (Fin graph.size × Fin graph.size)) :=
  match graph.localNode r active a, graph.localNode r active b with
  | some .end, some .end => some []
  | some (.send q u x), some (.send q' u' y) =>
    if q = q' ∧ u = u' then some [(graph.rep r active x, graph.rep r active y)] else none
  | some (.recv p u x), some (.recv p' u' y) =>
    if p = p' ∧ u = u' then some [(graph.rep r active x, graph.rep r active y)] else none
  | some (.select q ts), some (.select q' ts') =>
    if q = q' ∧ RecType.Graph.sameLabels ts ts' = true then
      some ((RecType.Graph.labelPairs ts ts').map fun pair => (graph.rep r active pair.1,
        graph.rep r active pair.2))
    else none
  | some (.branch p ts), some (.branch p' ts') =>
    if p = p' ∧ RecType.Graph.sameLabels ts ts' = true then
      some ((RecType.Graph.labelPairs ts ts').map fun pair => (graph.rep r active pair.1,
        graph.rep r active pair.2))
    else none
  | _, _ => none

/-- Explore the pairs of leaves reachable from a worklist by matching local nodes, checking
each pair once; `false` on a mismatch or when `fuel` runs out first. -/
def RecGlobalType.Graph.localExplore {P S L : Type} (graph : RecGlobalType.Graph P S L)
    (check : Fin graph.size → Fin graph.size → Option (List (Fin graph.size × Fin graph.size))) :
    Nat → List (Fin graph.size × Fin graph.size) → List (Fin graph.size × Fin graph.size) → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | fuel + 1, (a, b) :: rest, seen =>
    if seen.contains (a, b) then graph.localExplore check fuel rest seen
    else
      match check a b with
      | none => false
      | some next => graph.localExplore check fuel (next ++ rest) ((a, b) :: seen)

/-- Plain merging: for every reachable silent node at which `r` is not dormant, each of its
leaves has the same local tree as its representative leaf. -/
def RecGlobalType.Graph.mergeB {P S L : Type} [DecidableEq P] [DecidableEq S] [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) (r : P) : Bool :=
  let active := graph.activeNodes r
  let pairs := (graph.reachFrom graph.succs [graph.root]).flatMap fun position =>
    if graph.activeSilentB r active position then
      (graph.leaves r active position).map fun leaf => (graph.rep r active position, leaf)
    else []
  graph.localExplore (graph.localPairCheck r active)
    (pairs.length + graph.size * graph.size * (graph.maxOut graph.succs + 1) + 1) pairs []

/-- Position of a node in a stack, innermost first. -/
def RecGlobalType.Graph.stackIndex {P S L : Type} {graph : RecGlobalType.Graph P S L}
    (position : Fin graph.size) : List (Fin graph.size) → Option Nat
  | [] => none
  | top :: rest =>
    if position = top then some 0 else (RecGlobalType.Graph.stackIndex position rest).map (· + 1)

/-- Read back the local tree of a leaf as a local type: each action node becomes a binder
over its action, a node already on the stack becomes the variable of its binder, and a
dormant leaf becomes `end`. The bound `fuel` is the stack depth. -/
def RecGlobalType.Graph.readback {P S L : Type} [DecidableEq P] [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) (r : P) (active : List (Fin graph.size)) :
    Nat → List (Fin graph.size) → Fin graph.size → RecLocalType P S L
  | 0, _, _ => .end
  | fuel + 1, stack, position =>
    match RecGlobalType.Graph.stackIndex position stack with
    | some index => .var index
    | none =>
      match graph.localNode r active position with
      | some (.send q u next) =>
        .mu (.send q u (graph.readback r active fuel (position :: stack)
          (graph.rep r active next)))
      | some (.recv p u next) =>
        .mu (.recv p u (graph.readback r active fuel (position :: stack)
          (graph.rep r active next)))
      | some (.select q targets) =>
        .mu (.select q (targets.foldr (fun entry rest => .cons entry.1
          (graph.readback r active fuel (position :: stack) (graph.rep r active entry.2)) rest)
          .nil))
      | some (.branch p targets) =>
        .mu (.branch p (targets.foldr (fun entry rest => .cons entry.1
          (graph.readback r active fuel (position :: stack) (graph.rep r active entry.2)) rest)
          .nil))
      | _ => .end

/-! ## Decision procedures -/

/-- `r` is dormant at the root of the binding graph of `G`. -/
def RecGlobalType.dormantB {P S L : Type} [DecidableEq P] [DecidableEq L]
    (G : RecGlobalType P S L) (r : P) : Bool :=
  !(RecGlobalType.Graph.activeNodes G.resolve r).contains G.resolve.root

/-- No reachable node of the binding graph of `G` at which `r` is not dormant lies on a cycle
of role-silent edges. -/
def RecGlobalType.productiveB {P S L : Type} [DecidableEq P] [DecidableEq L]
    (G : RecGlobalType P S L) (r : P) : Bool :=
  RecGlobalType.Graph.productiveB G.resolve r

/-- Projection of a closed, guarded, label-valid global type onto `r`, computed on its
binding graph: no reachable principal self-interaction of `r`, role-local productivity,
plain merging of silent leaves, then readback from the representative leaf of the root. -/
def RecGlobalType.project? {P S L : Type} [DecidableEq P] [DecidableEq S] [DecidableEq L]
    (G : RecGlobalType P S L) (r : P) : Option (RecLocalType P S L) :=
  if G.closedAt 0 && G.guardedAt 0 && G.labelsCheck then
    let graph : RecGlobalType.Graph P S L := G.resolve
    if (graph.reachFrom graph.succs [graph.root]).all (fun position => !graph.selfB r position)
        && graph.productiveB r && graph.mergeB r then
      let active := graph.activeNodes r
      some (graph.readback r active (graph.size + 1) [] (graph.rep r active graph.root))
    else none
  else none

/-- `dormantB` decides dormancy on closed guarded types. -/
theorem RecGlobalType.dormantB_iff {P S L : Type} [DecidableEq P] [DecidableEq L]
    {G : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded) (r : P) :
    G.dormantB r = true ↔ G.Dormant r := by
  sorry

/-- `productiveB` decides role-local productivity on closed guarded types. -/
theorem RecGlobalType.productiveB_iff {P S L : Type} [DecidableEq P] [DecidableEq L]
    {G : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded) (r : P) :
    G.productiveB r = true ↔ G.Productive r := by
  sorry

/-- Soundness: a computed projection is a projection. -/
theorem RecGlobalType.project?_sound {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {G : RecGlobalType P S L} {r : P} {T : RecLocalType P S L}
    (h : G.project? r = some T) : RecGlobalType.Projects r G T := by
  sorry

/-- Completeness: on closed, guarded, label-valid types, every projection is computed, up to
regular-tree equality. -/
theorem RecGlobalType.project?_complete {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {G : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded)
    (hl : G.LabelsValid) {r : P} {T : RecLocalType P S L}
    (h : RecGlobalType.Projects r G T) :
    ∃ T', G.project? r = some T' ∧ T'.TreeEq T := by
  sorry

/-- A computed projection is closed, guarded and label-valid. -/
theorem RecGlobalType.project?_closed_guarded_labelsValid {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {G : RecGlobalType P S L} {r : P}
    {T : RecLocalType P S L} (h : G.project? r = some T) :
    T.Closed ∧ T.Guarded ∧ T.LabelsValid := by
  sorry

/-- Projections are unique up to regular-tree equality. -/
theorem RecGlobalType.Projects.unique {P S L : Type} [DecidableEq L] {r : P}
    {G : RecGlobalType P S L} {T T' : RecLocalType P S L}
    (h : RecGlobalType.Projects r G T) (h' : RecGlobalType.Projects r G T') : T.TreeEq T' := by
  sorry

/-- Projection is invariant under regular-tree equality of label-valid global types
(presentation and unfolding). -/
theorem RecGlobalType.Projects.of_treeEq {P S L : Type} [DecidableEq L] {r : P}
    {G G' : RecGlobalType P S L} {T : RecLocalType P S L} (hl' : G'.LabelsValid)
    (hG : G.TreeEq G') (h : RecGlobalType.Projects r G T) :
    RecGlobalType.Projects r G' T := by
  sorry

/-- Projection is closed under regular-tree equality of local types. -/
theorem RecGlobalType.Projects.treeEq_right {P S L : Type} [DecidableEq L] {r : P}
    {G : RecGlobalType P S L} {T T' : RecLocalType P S L} (hT : T.TreeEq T')
    (h : RecGlobalType.Projects r G T) : RecGlobalType.Projects r G T' := by
  sorry

/-- A role outside a closed, guarded, label-valid type projects to `end`. -/
theorem RecGlobalType.project?_of_not_mem_participants {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {G : RecGlobalType P S L} (hc : G.Closed)
    (hg : G.Guarded) (hl : G.LabelsValid) {r : P} (hr : r ∉ G.participants) :
    G.project? r = some .end := by
  sorry

/-- A reachable principal self-interaction makes its principal unprojectable. -/
theorem RecGlobalType.not_projectable_of_self {P S L : Type} [DecidableEq L] {r : P}
    {G G' : RecGlobalType P S L} (hreach : RecGlobalType.obsLTS.CanReach G G')
    (hself : (∃ u next, G'.hnf = .msg r r u next) ∨ ∃ bs, G'.hnf = RecGlobalType.choice r r bs) :
    ¬ RecGlobalType.Projectable r G := by
  sorry

/-- Well-formedness is decidable: the checks of closedness, guardedness and labels, then
`project?` at every participant. -/
instance RecGlobalType.decidableWellFormed {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] : DecidablePred (RecGlobalType.WellFormed (P := P) (S := S) (L := L)) :=
  fun G =>
    if h : G.Closed ∧ G.Guarded ∧ G.labelsCheck = true then
      decidable_of_iff (∀ r ∈ G.participants, (G.project? r).isSome = true) (by
        obtain ⟨hc, hg, hl⟩ := h
        have hl' := (RecGlobalType.labelsCheck_iff G).1 hl
        constructor
        · intro hp
          refine ⟨hc, hg, hl', fun r hr => ?_⟩
          obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 (hp r hr)
          exact ⟨T, RecGlobalType.project?_sound hT⟩
        · rintro ⟨-, -, -, hp⟩ r hr
          obtain ⟨T, hT⟩ := hp r hr
          obtain ⟨T', hT', -⟩ := RecGlobalType.project?_complete hc hg hl' hT
          rw [hT']
          rfl)
    else
      isFalse (fun hw => h ⟨hw.1, hw.2.1, (RecGlobalType.labelsCheck_iff G).2 hw.2.2.1⟩)

/-- Well-formedness is invariant under regular-tree equality of closed, guarded,
label-valid presentations. -/
theorem RecGlobalType.WellFormed.treeEq {P S L : Type} [DecidableEq P] [DecidableEq L]
    {G G' : RecGlobalType P S L} (h : G.WellFormed) (hc' : G'.Closed) (hg' : G'.Guarded)
    (hl' : G'.LabelsValid) (hG : G.TreeEq G') : G'.WellFormed := by
  sorry

/-! ## Agreement with finite projection -/

/-- The embedding keeps participants. -/
theorem GlobalType.participants_toRec {P S L : Type} [DecidableEq P] (G : GlobalType P S L) :
    G.toRec.participants = G.participants := by
  sorry

/-- F1: on label-well-formed finite global types, the recursive projection is defined exactly
when the finite one is. -/
theorem GlobalType.project?_toRec_isSome {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {G : GlobalType P S L} (hG : G.LabelsWellFormed) (r : P) :
    (G.toRec.project? r).isSome = (G.project r).isSome := by
  sorry

/-- F2: on label-well-formed finite global types, a finite projection is computed by the
recursive projection, up to regular-tree equality. -/
theorem GlobalType.project?_toRec {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {G : GlobalType P S L} (hG : G.LabelsWellFormed) {r : P}
    {t : LocalType P S L} (h : G.project r = some t) :
    ∃ T, G.toRec.project? r = some T ∧ T.TreeEq t.toRec := by
  sorry

/-- F3: the embedding is well-formed exactly when the finite global type is. -/
theorem GlobalType.wellFormed_toRec_iff {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] (G : GlobalType P S L) : G.toRec.WellFormed ↔ G.WellFormed := by
  sorry

/-! ## Inversions and silent induction -/

/-- Inversion at a dormant continuation. -/
theorem RecGlobalType.Projects.inv_dormant {P S L : Type} [DecidableEq L] {r : P}
    {G : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.Projects r G T)
    (hd : G.Dormant r) : T.hnf = .end := by
  sorry

/-- Inversion at a message sent by `r`. -/
theorem RecGlobalType.Projects.inv_send {P S L : Type} [DecidableEq L] {r q : P} {u : S}
    {G G' : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.Projects r G T)
    (hG : G.hnf = .msg r q u G') (hq : q ≠ r) :
    ∃ T', T.hnf = .send q u T' ∧ RecGlobalType.Projects r G' T' := by
  sorry

/-- Inversion at a message received by `r`. -/
theorem RecGlobalType.Projects.inv_recv {P S L : Type} [DecidableEq L] {r p : P} {u : S}
    {G G' : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.Projects r G T)
    (hG : G.hnf = .msg p r u G') (hp : p ≠ r) :
    ∃ T', T.hnf = .recv p u T' ∧ RecGlobalType.Projects r G' T' := by
  sorry

/-- Inversion at a choice made by `r`. -/
theorem RecGlobalType.Projects.inv_select {P S L : Type} [DecidableEq L] {r q : P}
    {G : RecGlobalType P S L} {bs : RecGlobalType.Branches P S L} {T : RecLocalType P S L}
    (h : RecGlobalType.Projects r G T) (hG : G.hnf = RecGlobalType.choice r q bs) (hq : q ≠ r) :
    ∃ ts, T.hnf = .select q ts ∧ (∀ l, l ∈ bs.labels ↔ l ∈ ts.labels) ∧
      ∀ l (G_l : RecGlobalType P S L) (T_l : RecLocalType P S L),
        bs.lookup l = some G_l → ts.lookup l = some T_l → RecGlobalType.Projects r G_l T_l := by
  sorry

/-- Inversion at a choice offered to `r`. -/
theorem RecGlobalType.Projects.inv_branch {P S L : Type} [DecidableEq L] {r p : P}
    {G : RecGlobalType P S L} {bs : RecGlobalType.Branches P S L} {T : RecLocalType P S L}
    (h : RecGlobalType.Projects r G T) (hG : G.hnf = RecGlobalType.choice p r bs) (hp : p ≠ r) :
    ∃ ts, T.hnf = .branch p ts ∧ (∀ l, l ∈ bs.labels ↔ l ∈ ts.labels) ∧
      ∀ l (G_l : RecGlobalType P S L) (T_l : RecLocalType P S L),
        bs.lookup l = some G_l → ts.lookup l = some T_l → RecGlobalType.Projects r G_l T_l := by
  sorry

/-- Inversion at a message silent for `r`: the continuation has the same projection. -/
theorem RecGlobalType.Projects.inv_silentMsg {P S L : Type} [DecidableEq L] {r p q : P}
    {u : S} {G G' : RecGlobalType P S L} {T : RecLocalType P S L}
    (h : RecGlobalType.Projects r G T) (hG : G.hnf = .msg p q u G') (hp : r ≠ p)
    (hq : r ≠ q) : RecGlobalType.Projects r G' T := by
  sorry

/-- Inversion at a choice silent for `r`: every branch has the same projection. -/
theorem RecGlobalType.Projects.inv_silentChoice {P S L : Type} [DecidableEq L] {r p q : P}
    {G G_l : RecGlobalType P S L} {bs : RecGlobalType.Branches P S L} {l : L}
    {T : RecLocalType P S L} (h : RecGlobalType.Projects r G T)
    (hG : G.hnf = RecGlobalType.choice p q bs) (hp : r ≠ p) (hq : r ≠ q)
    (hl : bs.lookup l = some G_l) :
    RecGlobalType.Projects r G_l T := by
  sorry

/-- Induction over the silent part of a projection layer: a property of leaves (dormant
continuations and actions of `r`) that is preserved upward through silent messages and
silent choices holds for every projection layer. -/
theorem RecGlobalType.ProjLeaf.silent_induction {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecLocalType P S L → Prop} {r : P}
    {motive : RecGlobalType P S L → RecLocalType P S L → Prop}
    (leaf : ∀ G T, RecGlobalType.ProjLeaf R r G T → (G.Dormant r ∨ G.Involved r) → motive G T)
    (silentMsg : ∀ G G' T (p q : P) (u : S), G.hnf = .msg p q u G' → r ≠ p → r ≠ q →
      ¬ G.Dormant r → RecGlobalType.ProjLeaf R r G' T → motive G' T → motive G T)
    (silentChoice : ∀ G T (p q : P) (bs : RecGlobalType.Branches P S L),
      G.hnf = RecGlobalType.choice p q bs → r ≠ p → r ≠ q → ¬ G.Dormant r → bs ≠ .nil →
      (∀ l (G_l : RecGlobalType P S L), (l, G_l) ∈ bs.entries →
        RecGlobalType.ProjLeaf R r G_l T ∧ motive G_l T) →
      motive G T)
    {G : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.ProjLeaf R r G T) :
    motive G T := by
  sorry

end Cslib.SessionTypes
