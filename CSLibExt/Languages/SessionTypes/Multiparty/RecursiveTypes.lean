/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.SessionTypes.Multiparty.Projection
public import Cslib.Foundations.Semantics.LTS.Bisimulation

/-!
# Multiparty session types: guarded recursive global and local types

Closed, action-guarded, equi-recursive global and local types for the synchronous,
participant-addressed fragment of `Multiparty.Projection`. This follows Honda, Yoshida and
Carbone, *Multiparty Asynchronous Session Types*, JACM 63(1), 2016: type variables occur
under action prefixes and recursion is read equi-recursively (9:13, 9:22), and a finite
`mu` presentation denotes a regular tree (Appendix A, 9:46-47). It is a project
specialization, not a verbatim source statement.

Contents:
* the carriers `RecGlobalType` and `RecLocalType` (de Bruijn indices: `mu` binds index 0
  in its body), closedness, guardedness, label validity, shifting, substitution, one-step
  unfolding and head normal form;
* regular-tree equality `TreeEq`, the strong bisimilarity of an observation system on head
  normal forms that observes completion, constructor, peer and payload, the head of a
  choice, and every label of a choice with its continuation (branch order is irrelevant);
* finite binding graphs (`resolve`), and the decision procedure `treeEqB` for `TreeEq` on
  closed guarded types;
* the embeddings `GlobalType.toRec` and `LocalType.toRec` of the finite types.

Guardedness is checked inside each variable's own binder: a prefix outside the binder does
not guard it, so `mu t. t`, `mu t. mu u. t` and `p -> q : U. mu t. t` are unguarded.
Equality is never decided by a fixed unfolding depth or by agreement on a bounded prefix.

Project-specific, not from the source: the de Bruijn representation, the observation
system, the graph decision procedure and the theorem statements. Projection, the global
transition system and process typing for recursive types are in separate modules; no
progress, fairness, completeness or maximality claim is made.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SessionTypes

/-- First entry with the given label in an association list, or `none`. -/
def labelLookup {L α : Type} [DecidableEq L] (label : L) : List (L × α) → Option α
  | [] => none
  | (entryLabel, value) :: rest =>
    if label = entryLabel then some value else labelLookup label rest

/-- Same label set (as sets) of two labelled successor lists. -/
def sameLabels {L α β : Type} [DecidableEq L] (branches : List (L × α))
    (branches' : List (L × β)) : Bool :=
  branches.all (fun entry => (labelLookup entry.1 branches').isSome) &&
    branches'.all (fun entry => (labelLookup entry.1 branches).isSome)

/-- Successor pairs of two labelled successor lists, paired by label. -/
def labelPairs {L α β : Type} [DecidableEq L] (branches : List (L × α))
    (branches' : List (L × β)) : List (α × β) :=
  branches.filterMap fun entry =>
    match labelLookup entry.1 branches, labelLookup entry.1 branches' with
    | some next, some next' => some (next, next')
    | _, _ => none

/-! ## Global types -/

mutual
/-- Guarded recursive global type over participants `P`, payload sorts `S` and choice labels
`L`: inaction, one message, a labelled choice, a recursion binder (binding index 0 in its
body) or a recursion variable. -/
inductive RecGlobalType (P S L : Type) where
  | end : RecGlobalType P S L
  | msg (sender receiver : P) (payload : S) (next : RecGlobalType P S L) :
    RecGlobalType P S L
  | choice (sender receiver : P) (branches : RecGlobalType.Branches P S L) :
    RecGlobalType P S L
  | mu (body : RecGlobalType P S L) : RecGlobalType P S L
  | var (index : Nat) : RecGlobalType P S L
deriving DecidableEq

/-- Ordered association list of labelled recursive global continuations. -/
inductive RecGlobalType.Branches (P S L : Type) where
  | nil : RecGlobalType.Branches P S L
  | cons (label : L) (head : RecGlobalType P S L) (tail : RecGlobalType.Branches P S L) :
    RecGlobalType.Branches P S L
deriving DecidableEq
end

/-- Association-list entries of a recursive global branch list, in order. -/
def RecGlobalType.Branches.entries {P S L : Type} (branches : RecGlobalType.Branches P S L) :
    List (L × RecGlobalType P S L) :=
  match branches with
  | .nil => []
  | .cons label head tail => (label, head) :: tail.entries

/-- Labels of a recursive global branch list, in order. -/
def RecGlobalType.Branches.labels {P S L : Type} (branches : RecGlobalType.Branches P S L) :
    List L :=
  branches.entries.map Prod.fst

/-- First match on the raw ordered list, or `none` if absent. -/
def RecGlobalType.Branches.lookup {P S L : Type} [DecidableEq L]
    (branches : RecGlobalType.Branches P S L) (label : L) : Option (RecGlobalType P S L) :=
  match branches with
  | .nil => none
  | .cons entryLabel head tail => if label = entryLabel then some head else tail.lookup label

mutual
/-- Number of syntactic positions (constructor occurrences) of a recursive global type. -/
def RecGlobalType.nodeCount {P S L : Type} : RecGlobalType P S L → Nat
  | .end => 1
  | .msg _ _ _ next => next.nodeCount + 1
  | .choice _ _ branches => branches.nodeCount + 1
  | .mu body => body.nodeCount + 1
  | .var _ => 1

/-- Number of syntactic positions of the continuations of a branch list. -/
def RecGlobalType.Branches.nodeCount {P S L : Type} : RecGlobalType.Branches P S L → Nat
  | .nil => 0
  | .cons _ head tail => head.nodeCount + tail.nodeCount
end

mutual
/-- Every variable is bound when `bound` binders enclose the type. -/
def RecGlobalType.closedAt {P S L : Type} : Nat → RecGlobalType P S L → Bool
  | _, .end => true
  | bound, .msg _ _ _ next => next.closedAt bound
  | bound, .choice _ _ branches => branches.closedAt bound
  | bound, .mu body => body.closedAt (bound + 1)
  | bound, .var index => decide (index < bound)

/-- Every variable of every continuation is bound under `bound` binders. -/
def RecGlobalType.Branches.closedAt {P S L : Type} : Nat → RecGlobalType.Branches P S L → Bool
  | _, .nil => true
  | bound, .cons _ head tail => head.closedAt bound && tail.closedAt bound
end

/-- A closed recursive global type has no free recursion variable. -/
def RecGlobalType.Closed {P S L : Type} (G : RecGlobalType P S L) : Prop :=
  G.closedAt 0 = true

/-- Closedness of recursive global types is decidable by `closedAt`. -/
instance RecGlobalType.decidableClosed {P S L : Type} (G : RecGlobalType P S L) :
    Decidable G.Closed :=
  inferInstanceAs (Decidable (G.closedAt 0 = true))

mutual
/-- Own-binder guard check. `entered` counts the binders entered since the last action
prefix: a message or choice resets it to zero, `mu` raises it, and `var index` passes
exactly when `entered ≤ index`, that is when its own binder lies outside that run. -/
def RecGlobalType.guardedAt {P S L : Type} : Nat → RecGlobalType P S L → Bool
  | _, .end => true
  | _, .msg _ _ _ next => next.guardedAt 0
  | _, .choice _ _ branches => branches.guardedAt
  | entered, .mu body => body.guardedAt (entered + 1)
  | entered, .var index => decide (entered ≤ index)

/-- Own-binder guard check of the continuations of a choice (each starts after a prefix). -/
def RecGlobalType.Branches.guardedAt {P S L : Type} : RecGlobalType.Branches P S L → Bool
  | .nil => true
  | .cons _ head tail => head.guardedAt 0 && tail.guardedAt
end

/-- Every variable is guarded by an action prefix strictly inside its own binder. -/
def RecGlobalType.Guarded {P S L : Type} (G : RecGlobalType P S L) : Prop :=
  G.guardedAt 0 = true

/-- Guardedness of recursive global types is decidable by `guardedAt`. -/
instance RecGlobalType.decidableGuarded {P S L : Type} (G : RecGlobalType P S L) :
    Decidable G.Guarded :=
  inferInstanceAs (Decidable (G.guardedAt 0 = true))

mutual
/-- Label validity: every choice has a nonempty branch list with distinct labels. -/
inductive RecGlobalType.LabelsValid {P S L : Type} : RecGlobalType P S L → Prop where
  | end : RecGlobalType.LabelsValid .end
  | msg {sender receiver : P} {payload : S} {next : RecGlobalType P S L} :
    RecGlobalType.LabelsValid next →
      RecGlobalType.LabelsValid (.msg sender receiver payload next)
  | choice {sender receiver : P} {branches : RecGlobalType.Branches P S L} :
    branches ≠ .nil → RecGlobalType.Branches.LabelsValid branches →
      RecGlobalType.LabelsValid (.choice sender receiver branches)
  | mu {body : RecGlobalType P S L} :
    RecGlobalType.LabelsValid body → RecGlobalType.LabelsValid (.mu body)
  | var {index : Nat} : RecGlobalType.LabelsValid (.var index)

/-- Label validity of a branch list: distinct labels and label-valid continuations. -/
inductive RecGlobalType.Branches.LabelsValid {P S L : Type} :
    RecGlobalType.Branches P S L → Prop where
  | nil : RecGlobalType.Branches.LabelsValid .nil
  | cons {label : L} {head : RecGlobalType P S L} {tail : RecGlobalType.Branches P S L} :
    label ∉ tail.labels → RecGlobalType.LabelsValid head →
      RecGlobalType.Branches.LabelsValid tail →
        RecGlobalType.Branches.LabelsValid (.cons label head tail)
end

mutual
/-- Boolean label-validity checker for recursive global types. -/
def RecGlobalType.labelsCheck {P S L : Type} [DecidableEq L] : RecGlobalType P S L → Bool
  | .end => true
  | .msg _ _ _ next => next.labelsCheck
  | .choice _ _ branches =>
    !branches.labels.isEmpty && decide branches.labels.Nodup && branches.labelsCheck
  | .mu body => body.labelsCheck
  | .var _ => true

/-- Boolean label-validity checker for recursive global branch lists. -/
def RecGlobalType.Branches.labelsCheck {P S L : Type} [DecidableEq L] :
    RecGlobalType.Branches P S L → Bool
  | .nil => true
  | .cons label head tail =>
    decide (label ∉ tail.labels) && head.labelsCheck && tail.labelsCheck
end

/-- The Boolean checker decides label validity of recursive global types. -/
theorem RecGlobalType.labelsCheck_iff {P S L : Type} [DecidableEq L] (G : RecGlobalType P S L) :
    G.labelsCheck = true ↔ G.LabelsValid := by
  sorry

mutual
/-- Shift every free index at least `cutoff` up by one. -/
def RecGlobalType.liftAt {P S L : Type} : Nat → RecGlobalType P S L → RecGlobalType P S L
  | _, .end => .end
  | cutoff, .msg sender receiver payload next =>
    .msg sender receiver payload (next.liftAt cutoff)
  | cutoff, .choice sender receiver branches => .choice sender receiver (branches.liftAt cutoff)
  | cutoff, .mu body => .mu (body.liftAt (cutoff + 1))
  | cutoff, .var index => if cutoff ≤ index then .var (index + 1) else .var index

/-- Shift every free index at least `cutoff` up by one in each continuation. -/
def RecGlobalType.Branches.liftAt {P S L : Type} :
    Nat → RecGlobalType.Branches P S L → RecGlobalType.Branches P S L
  | _, .nil => .nil
  | cutoff, .cons label head tail => .cons label (head.liftAt cutoff) (tail.liftAt cutoff)
end

mutual
/-- Substitute `value` for index `index`, lifting `value` under binders and lowering the
free indices above `index` (the binder of `index` is removed). -/
def RecGlobalType.substAt {P S L : Type} :
    RecGlobalType P S L → Nat → RecGlobalType P S L → RecGlobalType P S L
  | .end, _, _ => .end
  | .msg sender receiver payload next, index, value =>
    .msg sender receiver payload (next.substAt index value)
  | .choice sender receiver branches, index, value =>
    .choice sender receiver (branches.substAt index value)
  | .mu body, index, value => .mu (body.substAt (index + 1) (value.liftAt 0))
  | .var other, index, value =>
    if other < index then .var other else if other = index then value else .var (other - 1)

/-- Substitution in every continuation of a branch list. -/
def RecGlobalType.Branches.substAt {P S L : Type} :
    RecGlobalType.Branches P S L → Nat → RecGlobalType P S L → RecGlobalType.Branches P S L
  | .nil, _, _ => .nil
  | .cons label head tail, index, value =>
    .cons label (head.substAt index value) (tail.substAt index value)
end

/-- One-step unfolding: `mu body` becomes `body` with `mu body` for index 0; any other type
is unchanged. -/
def RecGlobalType.unfold {P S L : Type} : RecGlobalType P S L → RecGlobalType P S L
  | .mu body => body.substAt 0 (.mu body)
  | other => other

/-- Number of leading `mu` binders. -/
def RecGlobalType.leadingMus {P S L : Type} : RecGlobalType P S L → Nat
  | .mu body => body.leadingMus + 1
  | _ => 0

/-- Head normal form: unfold once per leading binder. The bound is structural (the number of
leading binders of the presentation), not a chosen fuel. -/
def RecGlobalType.hnf {P S L : Type} (G : RecGlobalType P S L) : RecGlobalType P S L :=
  RecGlobalType.unfold^[G.leadingMus] G

/-- Unfolding preserves closedness. -/
theorem RecGlobalType.closed_unfold {P S L : Type} {G : RecGlobalType P S L} (hc : G.Closed) :
    G.unfold.Closed := by
  sorry

/-- Unfolding a closed guarded type preserves guardedness. -/
theorem RecGlobalType.guarded_unfold {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) : G.unfold.Guarded := by
  sorry

/-- Unfolding preserves label validity. -/
theorem RecGlobalType.labelsValid_unfold {P S L : Type} {G : RecGlobalType P S L}
    (hl : G.LabelsValid) : G.unfold.LabelsValid := by
  sorry

/-- The head normal form of a closed type is closed. -/
theorem RecGlobalType.closed_hnf {P S L : Type} {G : RecGlobalType P S L} (hc : G.Closed) :
    G.hnf.Closed := by
  sorry

/-- The head normal form of a closed guarded type is guarded. -/
theorem RecGlobalType.guarded_hnf {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) : G.hnf.Guarded := by
  sorry

/-- The head normal form of a closed guarded type is not a binder. -/
theorem RecGlobalType.hnf_ne_mu {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) (body : RecGlobalType P S L) : G.hnf ≠ .mu body := by
  sorry

/-- The head normal form of a closed guarded type is not a variable. -/
theorem RecGlobalType.hnf_ne_var {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) (index : Nat) : G.hnf ≠ .var index := by
  sorry

/-- Observations of a recursive global type: completion, a message, the head of a choice,
or one label of a choice. -/
inductive RecGlobalType.Obs (P S L : Type) where
  | done : RecGlobalType.Obs P S L
  | msg (sender receiver : P) (payload : S) : RecGlobalType.Obs P S L
  | choiceHead (sender receiver : P) : RecGlobalType.Obs P S L
  | choice (sender receiver : P) (label : L) : RecGlobalType.Obs P S L
deriving DecidableEq

/-- Observation edges, read off the head normal form: completion and the head of a choice
are self-loops, a message leads to its continuation, and a label leads to the continuation
that `Branches.lookup` finds for it. -/
inductive RecGlobalType.ObsEdge {P S L : Type} [DecidableEq L] :
    RecGlobalType P S L → RecGlobalType.Obs P S L → RecGlobalType P S L → Prop where
  | done {G : RecGlobalType P S L} : G.hnf = .end → RecGlobalType.ObsEdge G .done G
  | msg {G next : RecGlobalType P S L} {sender receiver : P} {payload : S} :
    G.hnf = .msg sender receiver payload next →
      RecGlobalType.ObsEdge G (.msg sender receiver payload) next
  | choiceHead {G : RecGlobalType P S L} {sender receiver : P}
    {branches : RecGlobalType.Branches P S L} :
    G.hnf = .choice sender receiver branches →
      RecGlobalType.ObsEdge G (.choiceHead sender receiver) G
  | choice {G next : RecGlobalType P S L} {sender receiver : P}
    {branches : RecGlobalType.Branches P S L} {label : L} :
    G.hnf = .choice sender receiver branches → branches.lookup label = some next →
      RecGlobalType.ObsEdge G (.choice sender receiver label) next

/-- The observation system of recursive global types as a `Cslib.LTS`. -/
def RecGlobalType.obsLTS {P S L : Type} [DecidableEq L] :
    _root_.Cslib.LTS (RecGlobalType P S L) (RecGlobalType.Obs P S L) :=
  ⟨RecGlobalType.ObsEdge⟩

/-- Regular-tree equality of recursive global types: strong bisimilarity of the observation
system. It is not equality of presentations and not agreement on a bounded prefix. -/
def RecGlobalType.TreeEq {P S L : Type} [DecidableEq L] :
    RecGlobalType P S L → RecGlobalType P S L → Prop :=
  _root_.Cslib.LTS.HomBisimilarity RecGlobalType.obsLTS

/-- Exact correspondence of two heads for a relation on continuations: same constructor,
participants and payload; equal label sets, compared as sets; related continuations for
every label. -/
inductive RecGlobalType.HeadMatch {P S L : Type} [DecidableEq L]
    (R : RecGlobalType P S L → RecGlobalType P S L → Prop) :
    RecGlobalType P S L → RecGlobalType P S L → Prop where
  | done : RecGlobalType.HeadMatch R .end .end
  | msg {sender receiver : P} {payload : S} {next next' : RecGlobalType P S L} :
    R next next' →
      RecGlobalType.HeadMatch R (.msg sender receiver payload next)
        (.msg sender receiver payload next')
  | choice {sender receiver : P} {branches branches' : RecGlobalType.Branches P S L} :
    (∀ label, label ∈ branches.labels ↔ label ∈ branches'.labels) →
    (∀ label next next', branches.lookup label = some next →
      branches'.lookup label = some next' → R next next') →
      RecGlobalType.HeadMatch R (.choice sender receiver branches)
        (.choice sender receiver branches')

/-- Regular-tree equality is reflexive. -/
theorem RecGlobalType.TreeEq.refl {P S L : Type} [DecidableEq L] (G : RecGlobalType P S L) :
    G.TreeEq G := by
  sorry

/-- Regular-tree equality is symmetric. -/
theorem RecGlobalType.TreeEq.symm {P S L : Type} [DecidableEq L] {G G' : RecGlobalType P S L}
    (h : G.TreeEq G') : G'.TreeEq G := by
  sorry

/-- Regular-tree equality is transitive. -/
theorem RecGlobalType.TreeEq.trans {P S L : Type} [DecidableEq L]
    {G G' G'' : RecGlobalType P S L} (h : G.TreeEq G') (h' : G'.TreeEq G'') :
    G.TreeEq G'' := by
  sorry

/-- Regular-tree equality is an equivalence relation. -/
theorem RecGlobalType.treeEq_equivalence {P S L : Type} [DecidableEq L] :
    Equivalence (RecGlobalType.TreeEq (P := P) (S := S) (L := L)) := by
  sorry

/-- Coinduction: a relation whose related types have matching head normal forms is contained
in regular-tree equality. -/
theorem RecGlobalType.TreeEq.coind {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecGlobalType P S L → Prop}
    (hR : ∀ G G', R G G' → RecGlobalType.HeadMatch R G.hnf G'.hnf)
    {G G' : RecGlobalType P S L} (h : R G G') : G.TreeEq G' := by
  sorry

/-- On closed guarded types, regular-tree equality is exactly head correspondence with
tree-equal continuations. -/
theorem RecGlobalType.treeEq_iff_head {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded) (hc' : G'.Closed)
    (hg' : G'.Guarded) :
    G.TreeEq G' ↔ RecGlobalType.HeadMatch RecGlobalType.TreeEq G.hnf G'.hnf := by
  sorry

/-- Folding and unfolding denote the same tree. -/
theorem RecGlobalType.treeEq_unfold {P S L : Type} [DecidableEq L] {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) : G.TreeEq G.unfold := by
  sorry

/-- A closed guarded type and its head normal form denote the same tree. -/
theorem RecGlobalType.treeEq_hnf {P S L : Type} [DecidableEq L] {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) : G.TreeEq G.hnf := by
  sorry

/-! ## Global binding graphs and the decision of `TreeEq` -/

/-- A node of a global binding graph with successors of type `I`: completion, a message, a
choice with labelled successors, or an alias (a resolved binder or variable). -/
inductive RecGlobalType.Node (P S L I : Type) where
  | end : RecGlobalType.Node P S L I
  | msg (sender receiver : P) (payload : S) (next : I) : RecGlobalType.Node P S L I
  | choice (sender receiver : P) (branches : List (L × I)) : RecGlobalType.Node P S L I
  | alias (target : I) : RecGlobalType.Node P S L I
deriving DecidableEq

/-- Rename the successors of a node. -/
def RecGlobalType.Node.map {P S L I J : Type} (f : I → J) :
    RecGlobalType.Node P S L I → RecGlobalType.Node P S L J
  | .end => .end
  | .msg sender receiver payload next => .msg sender receiver payload (f next)
  | .choice sender receiver branches =>
    .choice sender receiver (branches.map fun entry => (entry.1, f entry.2))
  | .alias target => .alias (f target)

/-- A finite global binding graph: nodes indexed by `Fin size`, and a root. -/
structure RecGlobalType.Graph (P S L : Type) where
  /-- Number of nodes. -/
  size : Nat
  /-- The node the type starts at. -/
  root : Fin size
  /-- The nodes. -/
  node : Fin size → RecGlobalType.Node P S L (Fin size)

/-- Successor positions of the continuations of a branch list whose first continuation
starts at position `start`. -/
def RecGlobalType.branchTargets {P S L : Type} :
    Nat → List (L × RecGlobalType P S L) → List (L × Nat)
  | _, [] => []
  | start, (label, head) :: rest =>
    (label, start) :: RecGlobalType.branchTargets (start + head.nodeCount) rest

mutual
/-- Nodes of the positions of a type in pre-order, starting at position `start`; `binders`
lists the positions of the enclosing binders, innermost first. A binder is an alias of its
body; a variable is an alias of its binder (a free variable aliases itself). -/
def RecGlobalType.rawNodes {P S L : Type} :
    List Nat → Nat → RecGlobalType P S L → List (RecGlobalType.Node P S L Nat)
  | _, _, .end => [.end]
  | binders, start, .msg sender receiver payload next =>
    .msg sender receiver payload (start + 1) :: next.rawNodes binders (start + 1)
  | binders, start, .choice sender receiver branches =>
    .choice sender receiver (RecGlobalType.branchTargets (start + 1) branches.entries) ::
      branches.rawNodes binders (start + 1)
  | binders, start, .mu body => .alias (start + 1) :: body.rawNodes (start :: binders) (start + 1)
  | binders, start, .var index => [.alias (binders.getD index start)]

/-- Nodes of the continuations of a branch list, each after the previous one. -/
def RecGlobalType.Branches.rawNodes {P S L : Type} :
    List Nat → Nat → RecGlobalType.Branches P S L → List (RecGlobalType.Node P S L Nat)
  | _, _, .nil => []
  | binders, start, .cons _ head tail =>
    head.rawNodes binders start ++ tail.rawNodes binders (start + head.nodeCount)
end

/-- A type has at least one position. -/
theorem RecGlobalType.nodeCount_pos {P S L : Type} (G : RecGlobalType P S L) :
    0 < G.nodeCount := by
  cases G <;> simp [RecGlobalType.nodeCount]

/-- The binding graph of a type: one node per syntactic position, root at position 0.
Successor numbers are read modulo the size, which never changes them (each is a position of
the type). -/
def RecGlobalType.resolve {P S L : Type} (G : RecGlobalType P S L) : RecGlobalType.Graph P S L :=
  let raw := G.rawNodes [] 0
  { size := G.nodeCount
    root := ⟨0, G.nodeCount_pos⟩
    node := fun position =>
      ((raw[position.val]?).getD .end).map fun index =>
        ⟨index % G.nodeCount, Nat.mod_lt index G.nodeCount_pos⟩ }

/-- Follow aliases for at most `fuel` steps; `none` on an alias cycle. -/
def RecGlobalType.Graph.follow {P S L : Type} (graph : RecGlobalType.Graph P S L) :
    Nat → Fin graph.size → Option (RecGlobalType.Node P S L (Fin graph.size))
  | 0, _ => none
  | fuel + 1, position =>
    match graph.node position with
    | .alias target => graph.follow fuel target
    | other => some other

/-- The first non-alias node reached from a node; at most `size` aliases are followed, which
reaches it whenever no alias cycle intervenes. -/
def RecGlobalType.Graph.head {P S L : Type} (graph : RecGlobalType.Graph P S L)
    (position : Fin graph.size) : Option (RecGlobalType.Node P S L (Fin graph.size)) :=
  graph.follow graph.size position

/-- Observation edges of a global binding graph, as `ObsEdge` reads them off a type. -/
inductive RecGlobalType.Graph.Edge {P S L : Type} [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) :
    Fin graph.size → RecGlobalType.Obs P S L → Fin graph.size → Prop where
  | done {position : Fin graph.size} :
    graph.head position = some .end → RecGlobalType.Graph.Edge graph position .done position
  | msg {position next : Fin graph.size} {sender receiver : P} {payload : S} :
    graph.head position = some (.msg sender receiver payload next) →
      RecGlobalType.Graph.Edge graph position (.msg sender receiver payload) next
  | choiceHead {position : Fin graph.size} {sender receiver : P}
    {branches : List (L × Fin graph.size)} :
    graph.head position = some (.choice sender receiver branches) →
      RecGlobalType.Graph.Edge graph position (.choiceHead sender receiver) position
  | choice {position next : Fin graph.size} {sender receiver : P}
    {branches : List (L × Fin graph.size)} {label : L} :
    graph.head position = some (.choice sender receiver branches) →
      labelLookup label branches = some next →
        RecGlobalType.Graph.Edge graph position (.choice sender receiver label) next

/-- The observation system of a global binding graph as a `Cslib.LTS`. -/
def RecGlobalType.Graph.obsLTS {P S L : Type} [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) :
    _root_.Cslib.LTS (Fin graph.size) (RecGlobalType.Obs P S L) :=
  ⟨graph.Edge⟩

/-- Adequacy of binding graphs: a closed guarded type is bisimilar to the root of its graph. -/
theorem RecGlobalType.resolve_adequate {P S L : Type} [DecidableEq L] {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) :
    _root_.Cslib.LTS.Bisimilarity RecGlobalType.obsLTS G.resolve.obsLTS G G.resolve.root := by
  sorry

/-- Head check of a pair of nodes: `none` when the observations at the two heads differ,
else the pairs of successors reached by a common observation. Label sets are compared as
sets, and successors are paired by label. -/
def RecGlobalType.Graph.pairCheck {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] (graph graph' : RecGlobalType.Graph P S L) (position : Fin graph.size)
    (position' : Fin graph'.size) : Option (List (Fin graph.size × Fin graph'.size)) :=
  match graph.head position, graph'.head position' with
  | none, none => some []
  | some .end, some .end => some []
  | some (.msg sender receiver payload next), some (.msg sender' receiver' payload' next') =>
    if sender = sender' ∧ receiver = receiver' ∧ payload = payload' then some [(next, next')]
    else none
  | some (.choice sender receiver branches), some (.choice sender' receiver' branches') =>
    if sender = sender' ∧ receiver = receiver' ∧ sameLabels branches branches' = true then
      some (labelPairs branches branches')
    else none
  | _, _ => none

/-- Explore the pairs of nodes reachable from a worklist by common observations, checking
each pair once; `false` on a head mismatch, or if `fuel` runs out before the worklist does. -/
def RecGlobalType.Graph.explore {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] (graph graph' : RecGlobalType.Graph P S L) :
    Nat → List (Fin graph.size × Fin graph'.size) → List (Nat × Nat) → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | fuel + 1, (position, position') :: rest, seen =>
    if seen.contains (position.val, position'.val) then graph.explore graph' fuel rest seen
    else
      match graph.pairCheck graph' position position' with
      | none => false
      | some next =>
        graph.explore graph' fuel (next ++ rest) ((position.val, position'.val) :: seen)

/-- Decision procedure for regular-tree equality of recursive global types: explore the pairs
of graph nodes reachable from the two roots. The exploration bound is derived from the two
graph sizes (each pair is checked once and pushes at most one successor pair per label). -/
def RecGlobalType.treeEqB {P S L : Type} [DecidableEq P] [DecidableEq S] [DecidableEq L]
    (G G' : RecGlobalType P S L) : Bool :=
  let graph := G.resolve
  let graph' := G'.resolve
  graph.explore graph' (1 + graph.size * graph'.size * (graph.size + graph'.size + 1))
    [(graph.root, graph'.root)] []

/-- `treeEqB` decides regular-tree equality of closed guarded recursive global types. -/
theorem RecGlobalType.treeEqB_iff {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {G G' : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded)
    (hc' : G'.Closed) (hg' : G'.Guarded) : G.treeEqB G' = true ↔ G.TreeEq G' := by
  sorry

/-! ## Local types -/

mutual
/-- Guarded recursive local type: inaction, send or receive one payload to or from a peer,
select or branch over labelled continuations with one peer, a recursion binder (binding
index 0 in its body) or a recursion variable. -/
inductive RecLocalType (P S L : Type) where
  | end : RecLocalType P S L
  | send (peer : P) (payload : S) (next : RecLocalType P S L) : RecLocalType P S L
  | recv (peer : P) (payload : S) (next : RecLocalType P S L) : RecLocalType P S L
  | select (peer : P) (branches : RecLocalType.Branches P S L) : RecLocalType P S L
  | branch (peer : P) (branches : RecLocalType.Branches P S L) : RecLocalType P S L
  | mu (body : RecLocalType P S L) : RecLocalType P S L
  | var (index : Nat) : RecLocalType P S L
deriving DecidableEq

/-- Ordered association list of labelled recursive local continuations. -/
inductive RecLocalType.Branches (P S L : Type) where
  | nil : RecLocalType.Branches P S L
  | cons (label : L) (head : RecLocalType P S L) (tail : RecLocalType.Branches P S L) :
    RecLocalType.Branches P S L
deriving DecidableEq
end

/-- Association-list entries of a recursive local branch list, in order. -/
def RecLocalType.Branches.entries {P S L : Type} (branches : RecLocalType.Branches P S L) :
    List (L × RecLocalType P S L) :=
  match branches with
  | .nil => []
  | .cons label head tail => (label, head) :: tail.entries

/-- Labels of a recursive local branch list, in order. -/
def RecLocalType.Branches.labels {P S L : Type} (branches : RecLocalType.Branches P S L) :
    List L :=
  branches.entries.map Prod.fst

/-- First match on the raw ordered list, or `none` if absent. -/
def RecLocalType.Branches.lookup {P S L : Type} [DecidableEq L]
    (branches : RecLocalType.Branches P S L) (label : L) : Option (RecLocalType P S L) :=
  match branches with
  | .nil => none
  | .cons entryLabel head tail => if label = entryLabel then some head else tail.lookup label

mutual
/-- Number of syntactic positions (constructor occurrences) of a recursive local type. -/
def RecLocalType.nodeCount {P S L : Type} : RecLocalType P S L → Nat
  | .end => 1
  | .send _ _ next => next.nodeCount + 1
  | .recv _ _ next => next.nodeCount + 1
  | .select _ branches => branches.nodeCount + 1
  | .branch _ branches => branches.nodeCount + 1
  | .mu body => body.nodeCount + 1
  | .var _ => 1

/-- Number of syntactic positions of the continuations of a branch list. -/
def RecLocalType.Branches.nodeCount {P S L : Type} : RecLocalType.Branches P S L → Nat
  | .nil => 0
  | .cons _ head tail => head.nodeCount + tail.nodeCount
end

mutual
/-- Every variable is bound when `bound` binders enclose the type. -/
def RecLocalType.closedAt {P S L : Type} : Nat → RecLocalType P S L → Bool
  | _, .end => true
  | bound, .send _ _ next => next.closedAt bound
  | bound, .recv _ _ next => next.closedAt bound
  | bound, .select _ branches => branches.closedAt bound
  | bound, .branch _ branches => branches.closedAt bound
  | bound, .mu body => body.closedAt (bound + 1)
  | bound, .var index => decide (index < bound)

/-- Every variable of every continuation is bound under `bound` binders. -/
def RecLocalType.Branches.closedAt {P S L : Type} : Nat → RecLocalType.Branches P S L → Bool
  | _, .nil => true
  | bound, .cons _ head tail => head.closedAt bound && tail.closedAt bound
end

/-- A closed recursive local type has no free recursion variable. -/
def RecLocalType.Closed {P S L : Type} (T : RecLocalType P S L) : Prop :=
  T.closedAt 0 = true

/-- Closedness of recursive local types is decidable by `closedAt`. -/
instance RecLocalType.decidableClosed {P S L : Type} (T : RecLocalType P S L) :
    Decidable T.Closed :=
  inferInstanceAs (Decidable (T.closedAt 0 = true))

mutual
/-- Own-binder guard check, as `RecGlobalType.guardedAt`: send, receive, select and branch
are the action prefixes. -/
def RecLocalType.guardedAt {P S L : Type} : Nat → RecLocalType P S L → Bool
  | _, .end => true
  | _, .send _ _ next => next.guardedAt 0
  | _, .recv _ _ next => next.guardedAt 0
  | _, .select _ branches => branches.guardedAt
  | _, .branch _ branches => branches.guardedAt
  | entered, .mu body => body.guardedAt (entered + 1)
  | entered, .var index => decide (entered ≤ index)

/-- Own-binder guard check of the continuations of a select or branch. -/
def RecLocalType.Branches.guardedAt {P S L : Type} : RecLocalType.Branches P S L → Bool
  | .nil => true
  | .cons _ head tail => head.guardedAt 0 && tail.guardedAt
end

/-- Every variable is guarded by an action prefix strictly inside its own binder. -/
def RecLocalType.Guarded {P S L : Type} (T : RecLocalType P S L) : Prop :=
  T.guardedAt 0 = true

/-- Guardedness of recursive local types is decidable by `guardedAt`. -/
instance RecLocalType.decidableGuarded {P S L : Type} (T : RecLocalType P S L) :
    Decidable T.Guarded :=
  inferInstanceAs (Decidable (T.guardedAt 0 = true))

mutual
/-- Label validity: every select and branch has a nonempty list with distinct labels. -/
inductive RecLocalType.LabelsValid {P S L : Type} : RecLocalType P S L → Prop where
  | end : RecLocalType.LabelsValid .end
  | send {peer : P} {payload : S} {next : RecLocalType P S L} :
    RecLocalType.LabelsValid next → RecLocalType.LabelsValid (.send peer payload next)
  | recv {peer : P} {payload : S} {next : RecLocalType P S L} :
    RecLocalType.LabelsValid next → RecLocalType.LabelsValid (.recv peer payload next)
  | select {peer : P} {branches : RecLocalType.Branches P S L} :
    branches ≠ .nil → RecLocalType.Branches.LabelsValid branches →
      RecLocalType.LabelsValid (.select peer branches)
  | branch {peer : P} {branches : RecLocalType.Branches P S L} :
    branches ≠ .nil → RecLocalType.Branches.LabelsValid branches →
      RecLocalType.LabelsValid (.branch peer branches)
  | mu {body : RecLocalType P S L} :
    RecLocalType.LabelsValid body → RecLocalType.LabelsValid (.mu body)
  | var {index : Nat} : RecLocalType.LabelsValid (.var index)

/-- Label validity of a branch list: distinct labels and label-valid continuations. -/
inductive RecLocalType.Branches.LabelsValid {P S L : Type} :
    RecLocalType.Branches P S L → Prop where
  | nil : RecLocalType.Branches.LabelsValid .nil
  | cons {label : L} {head : RecLocalType P S L} {tail : RecLocalType.Branches P S L} :
    label ∉ tail.labels → RecLocalType.LabelsValid head →
      RecLocalType.Branches.LabelsValid tail →
        RecLocalType.Branches.LabelsValid (.cons label head tail)
end

mutual
/-- Boolean label-validity checker for recursive local types. -/
def RecLocalType.labelsCheck {P S L : Type} [DecidableEq L] : RecLocalType P S L → Bool
  | .end => true
  | .send _ _ next => next.labelsCheck
  | .recv _ _ next => next.labelsCheck
  | .select _ branches =>
    !branches.labels.isEmpty && decide branches.labels.Nodup && branches.labelsCheck
  | .branch _ branches =>
    !branches.labels.isEmpty && decide branches.labels.Nodup && branches.labelsCheck
  | .mu body => body.labelsCheck
  | .var _ => true

/-- Boolean label-validity checker for recursive local branch lists. -/
def RecLocalType.Branches.labelsCheck {P S L : Type} [DecidableEq L] :
    RecLocalType.Branches P S L → Bool
  | .nil => true
  | .cons label head tail =>
    decide (label ∉ tail.labels) && head.labelsCheck && tail.labelsCheck
end

/-- The Boolean checker decides label validity of recursive local types. -/
theorem RecLocalType.labelsCheck_iff {P S L : Type} [DecidableEq L] (T : RecLocalType P S L) :
    T.labelsCheck = true ↔ T.LabelsValid := by
  sorry

mutual
/-- Shift every free index at least `cutoff` up by one. -/
def RecLocalType.liftAt {P S L : Type} : Nat → RecLocalType P S L → RecLocalType P S L
  | _, .end => .end
  | cutoff, .send peer payload next => .send peer payload (next.liftAt cutoff)
  | cutoff, .recv peer payload next => .recv peer payload (next.liftAt cutoff)
  | cutoff, .select peer branches => .select peer (branches.liftAt cutoff)
  | cutoff, .branch peer branches => .branch peer (branches.liftAt cutoff)
  | cutoff, .mu body => .mu (body.liftAt (cutoff + 1))
  | cutoff, .var index => if cutoff ≤ index then .var (index + 1) else .var index

/-- Shift every free index at least `cutoff` up by one in each continuation. -/
def RecLocalType.Branches.liftAt {P S L : Type} :
    Nat → RecLocalType.Branches P S L → RecLocalType.Branches P S L
  | _, .nil => .nil
  | cutoff, .cons label head tail => .cons label (head.liftAt cutoff) (tail.liftAt cutoff)
end

mutual
/-- Substitute `value` for index `index`, as `RecGlobalType.substAt`. -/
def RecLocalType.substAt {P S L : Type} :
    RecLocalType P S L → Nat → RecLocalType P S L → RecLocalType P S L
  | .end, _, _ => .end
  | .send peer payload next, index, value => .send peer payload (next.substAt index value)
  | .recv peer payload next, index, value => .recv peer payload (next.substAt index value)
  | .select peer branches, index, value => .select peer (branches.substAt index value)
  | .branch peer branches, index, value => .branch peer (branches.substAt index value)
  | .mu body, index, value => .mu (body.substAt (index + 1) (value.liftAt 0))
  | .var other, index, value =>
    if other < index then .var other else if other = index then value else .var (other - 1)

/-- Substitution in every continuation of a branch list. -/
def RecLocalType.Branches.substAt {P S L : Type} :
    RecLocalType.Branches P S L → Nat → RecLocalType P S L → RecLocalType.Branches P S L
  | .nil, _, _ => .nil
  | .cons label head tail, index, value =>
    .cons label (head.substAt index value) (tail.substAt index value)
end

/-- One-step unfolding: `mu body` becomes `body` with `mu body` for index 0; any other type
is unchanged. -/
def RecLocalType.unfold {P S L : Type} : RecLocalType P S L → RecLocalType P S L
  | .mu body => body.substAt 0 (.mu body)
  | other => other

/-- Number of leading `mu` binders. -/
def RecLocalType.leadingMus {P S L : Type} : RecLocalType P S L → Nat
  | .mu body => body.leadingMus + 1
  | _ => 0

/-- Head normal form: unfold once per leading binder. -/
def RecLocalType.hnf {P S L : Type} (T : RecLocalType P S L) : RecLocalType P S L :=
  RecLocalType.unfold^[T.leadingMus] T

/-- Unfolding preserves closedness. -/
theorem RecLocalType.closed_unfold {P S L : Type} {T : RecLocalType P S L} (hc : T.Closed) :
    T.unfold.Closed := by
  sorry

/-- Unfolding a closed guarded type preserves guardedness. -/
theorem RecLocalType.guarded_unfold {P S L : Type} {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) : T.unfold.Guarded := by
  sorry

/-- Unfolding preserves label validity. -/
theorem RecLocalType.labelsValid_unfold {P S L : Type} {T : RecLocalType P S L}
    (hl : T.LabelsValid) : T.unfold.LabelsValid := by
  sorry

/-- The head normal form of a closed type is closed. -/
theorem RecLocalType.closed_hnf {P S L : Type} {T : RecLocalType P S L} (hc : T.Closed) :
    T.hnf.Closed := by
  sorry

/-- The head normal form of a closed guarded type is guarded. -/
theorem RecLocalType.guarded_hnf {P S L : Type} {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) : T.hnf.Guarded := by
  sorry

/-- The head normal form of a closed guarded type is not a binder. -/
theorem RecLocalType.hnf_ne_mu {P S L : Type} {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) (body : RecLocalType P S L) : T.hnf ≠ .mu body := by
  sorry

/-- The head normal form of a closed guarded type is not a variable. -/
theorem RecLocalType.hnf_ne_var {P S L : Type} {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) (index : Nat) : T.hnf ≠ .var index := by
  sorry

/-- Observations of a recursive local type: completion, a send or receive, the head of a
select or branch, or one of its labels. -/
inductive RecLocalType.Obs (P S L : Type) where
  | done : RecLocalType.Obs P S L
  | send (peer : P) (payload : S) : RecLocalType.Obs P S L
  | recv (peer : P) (payload : S) : RecLocalType.Obs P S L
  | selectHead (peer : P) : RecLocalType.Obs P S L
  | branchHead (peer : P) : RecLocalType.Obs P S L
  | select (peer : P) (label : L) : RecLocalType.Obs P S L
  | branch (peer : P) (label : L) : RecLocalType.Obs P S L
deriving DecidableEq

/-- Observation edges, read off the head normal form, as `RecGlobalType.ObsEdge`. -/
inductive RecLocalType.ObsEdge {P S L : Type} [DecidableEq L] :
    RecLocalType P S L → RecLocalType.Obs P S L → RecLocalType P S L → Prop where
  | done {T : RecLocalType P S L} : T.hnf = .end → RecLocalType.ObsEdge T .done T
  | send {T next : RecLocalType P S L} {peer : P} {payload : S} :
    T.hnf = .send peer payload next → RecLocalType.ObsEdge T (.send peer payload) next
  | recv {T next : RecLocalType P S L} {peer : P} {payload : S} :
    T.hnf = .recv peer payload next → RecLocalType.ObsEdge T (.recv peer payload) next
  | selectHead {T : RecLocalType P S L} {peer : P} {branches : RecLocalType.Branches P S L} :
    T.hnf = .select peer branches → RecLocalType.ObsEdge T (.selectHead peer) T
  | branchHead {T : RecLocalType P S L} {peer : P} {branches : RecLocalType.Branches P S L} :
    T.hnf = .branch peer branches → RecLocalType.ObsEdge T (.branchHead peer) T
  | select {T next : RecLocalType P S L} {peer : P} {branches : RecLocalType.Branches P S L}
    {label : L} :
    T.hnf = .select peer branches → branches.lookup label = some next →
      RecLocalType.ObsEdge T (.select peer label) next
  | branch {T next : RecLocalType P S L} {peer : P} {branches : RecLocalType.Branches P S L}
    {label : L} :
    T.hnf = .branch peer branches → branches.lookup label = some next →
      RecLocalType.ObsEdge T (.branch peer label) next

/-- The observation system of recursive local types as a `Cslib.LTS`. -/
def RecLocalType.obsLTS {P S L : Type} [DecidableEq L] :
    _root_.Cslib.LTS (RecLocalType P S L) (RecLocalType.Obs P S L) :=
  ⟨RecLocalType.ObsEdge⟩

/-- Regular-tree equality of recursive local types: strong bisimilarity of the observation
system. -/
def RecLocalType.TreeEq {P S L : Type} [DecidableEq L] :
    RecLocalType P S L → RecLocalType P S L → Prop :=
  _root_.Cslib.LTS.HomBisimilarity RecLocalType.obsLTS

/-- Exact correspondence of two local heads for a relation on continuations. -/
inductive RecLocalType.HeadMatch {P S L : Type} [DecidableEq L]
    (R : RecLocalType P S L → RecLocalType P S L → Prop) :
    RecLocalType P S L → RecLocalType P S L → Prop where
  | done : RecLocalType.HeadMatch R .end .end
  | send {peer : P} {payload : S} {next next' : RecLocalType P S L} :
    R next next' → RecLocalType.HeadMatch R (.send peer payload next) (.send peer payload next')
  | recv {peer : P} {payload : S} {next next' : RecLocalType P S L} :
    R next next' → RecLocalType.HeadMatch R (.recv peer payload next) (.recv peer payload next')
  | select {peer : P} {branches branches' : RecLocalType.Branches P S L} :
    (∀ label, label ∈ branches.labels ↔ label ∈ branches'.labels) →
    (∀ label next next', branches.lookup label = some next →
      branches'.lookup label = some next' → R next next') →
      RecLocalType.HeadMatch R (.select peer branches) (.select peer branches')
  | branch {peer : P} {branches branches' : RecLocalType.Branches P S L} :
    (∀ label, label ∈ branches.labels ↔ label ∈ branches'.labels) →
    (∀ label next next', branches.lookup label = some next →
      branches'.lookup label = some next' → R next next') →
      RecLocalType.HeadMatch R (.branch peer branches) (.branch peer branches')

/-- Regular-tree equality is reflexive. -/
theorem RecLocalType.TreeEq.refl {P S L : Type} [DecidableEq L] (T : RecLocalType P S L) :
    T.TreeEq T := by
  sorry

/-- Regular-tree equality is symmetric. -/
theorem RecLocalType.TreeEq.symm {P S L : Type} [DecidableEq L] {T T' : RecLocalType P S L}
    (h : T.TreeEq T') : T'.TreeEq T := by
  sorry

/-- Regular-tree equality is transitive. -/
theorem RecLocalType.TreeEq.trans {P S L : Type} [DecidableEq L]
    {T T' T'' : RecLocalType P S L} (h : T.TreeEq T') (h' : T'.TreeEq T'') :
    T.TreeEq T'' := by
  sorry

/-- Regular-tree equality is an equivalence relation. -/
theorem RecLocalType.treeEq_equivalence {P S L : Type} [DecidableEq L] :
    Equivalence (RecLocalType.TreeEq (P := P) (S := S) (L := L)) := by
  sorry

/-- Coinduction: a relation whose related types have matching head normal forms is contained
in regular-tree equality. -/
theorem RecLocalType.TreeEq.coind {P S L : Type} [DecidableEq L]
    {R : RecLocalType P S L → RecLocalType P S L → Prop}
    (hR : ∀ T T', R T T' → RecLocalType.HeadMatch R T.hnf T'.hnf)
    {T T' : RecLocalType P S L} (h : R T T') : T.TreeEq T' := by
  sorry

/-- On closed guarded types, regular-tree equality is exactly head correspondence with
tree-equal continuations. -/
theorem RecLocalType.treeEq_iff_head {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} (hc : T.Closed) (hg : T.Guarded) (hc' : T'.Closed)
    (hg' : T'.Guarded) :
    T.TreeEq T' ↔ RecLocalType.HeadMatch RecLocalType.TreeEq T.hnf T'.hnf := by
  sorry

/-- Folding and unfolding denote the same tree. -/
theorem RecLocalType.treeEq_unfold {P S L : Type} [DecidableEq L] {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) : T.TreeEq T.unfold := by
  sorry

/-- A closed guarded type and its head normal form denote the same tree. -/
theorem RecLocalType.treeEq_hnf {P S L : Type} [DecidableEq L] {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) : T.TreeEq T.hnf := by
  sorry

/-! ## Local binding graphs and the decision of `TreeEq` -/

/-- A node of a local binding graph with successors of type `I`. -/
inductive RecLocalType.Node (P S L I : Type) where
  | end : RecLocalType.Node P S L I
  | send (peer : P) (payload : S) (next : I) : RecLocalType.Node P S L I
  | recv (peer : P) (payload : S) (next : I) : RecLocalType.Node P S L I
  | select (peer : P) (branches : List (L × I)) : RecLocalType.Node P S L I
  | branch (peer : P) (branches : List (L × I)) : RecLocalType.Node P S L I
  | alias (target : I) : RecLocalType.Node P S L I
deriving DecidableEq

/-- Rename the successors of a node. -/
def RecLocalType.Node.map {P S L I J : Type} (f : I → J) :
    RecLocalType.Node P S L I → RecLocalType.Node P S L J
  | .end => .end
  | .send peer payload next => .send peer payload (f next)
  | .recv peer payload next => .recv peer payload (f next)
  | .select peer branches => .select peer (branches.map fun entry => (entry.1, f entry.2))
  | .branch peer branches => .branch peer (branches.map fun entry => (entry.1, f entry.2))
  | .alias target => .alias (f target)

/-- A finite local binding graph: nodes indexed by `Fin size`, and a root. -/
structure RecLocalType.Graph (P S L : Type) where
  /-- Number of nodes. -/
  size : Nat
  /-- The node the type starts at. -/
  root : Fin size
  /-- The nodes. -/
  node : Fin size → RecLocalType.Node P S L (Fin size)

/-- Successor positions of the continuations of a branch list whose first continuation
starts at position `start`. -/
def RecLocalType.branchTargets {P S L : Type} :
    Nat → List (L × RecLocalType P S L) → List (L × Nat)
  | _, [] => []
  | start, (label, head) :: rest =>
    (label, start) :: RecLocalType.branchTargets (start + head.nodeCount) rest

mutual
/-- Nodes of the positions of a local type in pre-order, as `RecGlobalType.rawNodes`. -/
def RecLocalType.rawNodes {P S L : Type} :
    List Nat → Nat → RecLocalType P S L → List (RecLocalType.Node P S L Nat)
  | _, _, .end => [.end]
  | binders, start, .send peer payload next =>
    .send peer payload (start + 1) :: next.rawNodes binders (start + 1)
  | binders, start, .recv peer payload next =>
    .recv peer payload (start + 1) :: next.rawNodes binders (start + 1)
  | binders, start, .select peer branches =>
    .select peer (RecLocalType.branchTargets (start + 1) branches.entries) ::
      branches.rawNodes binders (start + 1)
  | binders, start, .branch peer branches =>
    .branch peer (RecLocalType.branchTargets (start + 1) branches.entries) ::
      branches.rawNodes binders (start + 1)
  | binders, start, .mu body => .alias (start + 1) :: body.rawNodes (start :: binders) (start + 1)
  | binders, start, .var index => [.alias (binders.getD index start)]

/-- Nodes of the continuations of a branch list, each after the previous one. -/
def RecLocalType.Branches.rawNodes {P S L : Type} :
    List Nat → Nat → RecLocalType.Branches P S L → List (RecLocalType.Node P S L Nat)
  | _, _, .nil => []
  | binders, start, .cons _ head tail =>
    head.rawNodes binders start ++ tail.rawNodes binders (start + head.nodeCount)
end

/-- A local type has at least one position. -/
theorem RecLocalType.nodeCount_pos {P S L : Type} (T : RecLocalType P S L) :
    0 < T.nodeCount := by
  cases T <;> simp [RecLocalType.nodeCount]

/-- The binding graph of a local type: one node per syntactic position, root at position 0. -/
def RecLocalType.resolve {P S L : Type} (T : RecLocalType P S L) : RecLocalType.Graph P S L :=
  let raw := T.rawNodes [] 0
  { size := T.nodeCount
    root := ⟨0, T.nodeCount_pos⟩
    node := fun position =>
      ((raw[position.val]?).getD .end).map fun index =>
        ⟨index % T.nodeCount, Nat.mod_lt index T.nodeCount_pos⟩ }

/-- Follow aliases for at most `fuel` steps; `none` on an alias cycle. -/
def RecLocalType.Graph.follow {P S L : Type} (graph : RecLocalType.Graph P S L) :
    Nat → Fin graph.size → Option (RecLocalType.Node P S L (Fin graph.size))
  | 0, _ => none
  | fuel + 1, position =>
    match graph.node position with
    | .alias target => graph.follow fuel target
    | other => some other

/-- The first non-alias node reached from a node, following at most `size` aliases. -/
def RecLocalType.Graph.head {P S L : Type} (graph : RecLocalType.Graph P S L)
    (position : Fin graph.size) : Option (RecLocalType.Node P S L (Fin graph.size)) :=
  graph.follow graph.size position

/-- Observation edges of a local binding graph, as `RecLocalType.ObsEdge` reads them. -/
inductive RecLocalType.Graph.Edge {P S L : Type} [DecidableEq L]
    (graph : RecLocalType.Graph P S L) :
    Fin graph.size → RecLocalType.Obs P S L → Fin graph.size → Prop where
  | done {position : Fin graph.size} :
    graph.head position = some .end → RecLocalType.Graph.Edge graph position .done position
  | send {position next : Fin graph.size} {peer : P} {payload : S} :
    graph.head position = some (.send peer payload next) →
      RecLocalType.Graph.Edge graph position (.send peer payload) next
  | recv {position next : Fin graph.size} {peer : P} {payload : S} :
    graph.head position = some (.recv peer payload next) →
      RecLocalType.Graph.Edge graph position (.recv peer payload) next
  | selectHead {position : Fin graph.size} {peer : P} {branches : List (L × Fin graph.size)} :
    graph.head position = some (.select peer branches) →
      RecLocalType.Graph.Edge graph position (.selectHead peer) position
  | branchHead {position : Fin graph.size} {peer : P} {branches : List (L × Fin graph.size)} :
    graph.head position = some (.branch peer branches) →
      RecLocalType.Graph.Edge graph position (.branchHead peer) position
  | select {position next : Fin graph.size} {peer : P} {branches : List (L × Fin graph.size)}
    {label : L} :
    graph.head position = some (.select peer branches) → labelLookup label branches = some next →
      RecLocalType.Graph.Edge graph position (.select peer label) next
  | branch {position next : Fin graph.size} {peer : P} {branches : List (L × Fin graph.size)}
    {label : L} :
    graph.head position = some (.branch peer branches) → labelLookup label branches = some next →
      RecLocalType.Graph.Edge graph position (.branch peer label) next

/-- The observation system of a local binding graph as a `Cslib.LTS`. -/
def RecLocalType.Graph.obsLTS {P S L : Type} [DecidableEq L] (graph : RecLocalType.Graph P S L) :
    _root_.Cslib.LTS (Fin graph.size) (RecLocalType.Obs P S L) :=
  ⟨graph.Edge⟩

/-- Adequacy of binding graphs: a closed guarded local type is bisimilar to the root of its
graph. -/
theorem RecLocalType.resolve_adequate {P S L : Type} [DecidableEq L] {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) :
    _root_.Cslib.LTS.Bisimilarity RecLocalType.obsLTS T.resolve.obsLTS T T.resolve.root := by
  sorry

/-- Head check of a pair of local nodes, as `RecGlobalType.Graph.pairCheck`. -/
def RecLocalType.Graph.pairCheck {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] (graph graph' : RecLocalType.Graph P S L) (position : Fin graph.size)
    (position' : Fin graph'.size) : Option (List (Fin graph.size × Fin graph'.size)) :=
  match graph.head position, graph'.head position' with
  | none, none => some []
  | some .end, some .end => some []
  | some (.send peer payload next), some (.send peer' payload' next') =>
    if peer = peer' ∧ payload = payload' then some [(next, next')] else none
  | some (.recv peer payload next), some (.recv peer' payload' next') =>
    if peer = peer' ∧ payload = payload' then some [(next, next')] else none
  | some (.select peer branches), some (.select peer' branches') =>
    if peer = peer' ∧ sameLabels branches branches' = true then
      some (labelPairs branches branches')
    else none
  | some (.branch peer branches), some (.branch peer' branches') =>
    if peer = peer' ∧ sameLabels branches branches' = true then
      some (labelPairs branches branches')
    else none
  | _, _ => none

/-- Explore the pairs of local nodes reachable from a worklist, as
`RecGlobalType.Graph.explore`. -/
def RecLocalType.Graph.explore {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] (graph graph' : RecLocalType.Graph P S L) :
    Nat → List (Fin graph.size × Fin graph'.size) → List (Nat × Nat) → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | fuel + 1, (position, position') :: rest, seen =>
    if seen.contains (position.val, position'.val) then graph.explore graph' fuel rest seen
    else
      match graph.pairCheck graph' position position' with
      | none => false
      | some next =>
        graph.explore graph' fuel (next ++ rest) ((position.val, position'.val) :: seen)

/-- Decision procedure for regular-tree equality of recursive local types. -/
def RecLocalType.treeEqB {P S L : Type} [DecidableEq P] [DecidableEq S] [DecidableEq L]
    (T T' : RecLocalType P S L) : Bool :=
  let graph := T.resolve
  let graph' := T'.resolve
  graph.explore graph' (1 + graph.size * graph'.size * (graph.size + graph'.size + 1))
    [(graph.root, graph'.root)] []

/-- `treeEqB` decides regular-tree equality of closed guarded recursive local types. -/
theorem RecLocalType.treeEqB_iff {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {T T' : RecLocalType P S L} (hc : T.Closed) (hg : T.Guarded)
    (hc' : T'.Closed) (hg' : T'.Guarded) : T.treeEqB T' = true ↔ T.TreeEq T' := by
  sorry

/-! ## Embedding of the finite types -/

mutual
/-- The recursive global type of a finite global type. -/
def GlobalType.toRec {P S L : Type} : GlobalType P S L → RecGlobalType P S L
  | .end => .end
  | .msg sender receiver payload next => .msg sender receiver payload next.toRec
  | .choice sender receiver branches => .choice sender receiver branches.toRec

/-- The recursive branch list of a finite global branch list. -/
def GlobalType.Branches.toRec {P S L : Type} :
    GlobalType.Branches P S L → RecGlobalType.Branches P S L
  | .nil => .nil
  | .cons label head tail => .cons label head.toRec tail.toRec
end

mutual
/-- The recursive local type of a finite local type. -/
def LocalType.toRec {P S L : Type} : LocalType P S L → RecLocalType P S L
  | .end => .end
  | .send peer payload next => .send peer payload next.toRec
  | .recv peer payload next => .recv peer payload next.toRec
  | .select peer branches => .select peer branches.toRec
  | .branch peer branches => .branch peer branches.toRec

/-- The recursive branch list of a finite local branch list. -/
def LocalType.Branches.toRec {P S L : Type} :
    LocalType.Branches P S L → RecLocalType.Branches P S L
  | .nil => .nil
  | .cons label head tail => .cons label head.toRec tail.toRec
end

/-- Embedded finite global types are closed. -/
theorem GlobalType.toRec_closed {P S L : Type} (G : GlobalType P S L) : G.toRec.Closed := by
  sorry

/-- Embedded finite global types are guarded. -/
theorem GlobalType.toRec_guarded {P S L : Type} (G : GlobalType P S L) : G.toRec.Guarded := by
  sorry

/-- The embedding is label-valid exactly for label-well-formed finite global types. -/
theorem GlobalType.labelsValid_toRec_iff {P S L : Type} (G : GlobalType P S L) :
    G.toRec.LabelsValid ↔ G.LabelsWellFormed := by
  sorry

/-- Embedded finite local types are closed. -/
theorem LocalType.toRec_closed {P S L : Type} (T : LocalType P S L) : T.toRec.Closed := by
  sorry

/-- Embedded finite local types are guarded. -/
theorem LocalType.toRec_guarded {P S L : Type} (T : LocalType P S L) : T.toRec.Guarded := by
  sorry

/-- On well-formed finite local types (distinct labels; empty lists allowed), regular-tree
equality of the embeddings is the brace equality of plain merging. -/
theorem LocalType.treeEq_toRec_iff_braceEq {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {T T' : LocalType P S L} (hT : T.WellFormed) (hT' : T'.WellFormed) :
    T.toRec.TreeEq T'.toRec ↔ T.braceEq T' = true := by
  sorry

end Cslib.SessionTypes
