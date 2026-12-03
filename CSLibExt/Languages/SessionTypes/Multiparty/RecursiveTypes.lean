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
* the generic carrier `RecType A C L` (de Bruijn indices: `mu` binds index 0 in its body)
  with action heads `A`, choice heads `C` and labels `L`, closedness, guardedness, label
  validity, shifting, substitution, one-step unfolding and head normal form;
* regular-tree equality `TreeEq`, the strong bisimilarity of an observation system on head
  normal forms that observes completion, each action with its head, the head of a choice,
  and every label of a choice with its continuation. Read as branch-order-independent
  session-tree equality, this is for closed, guarded, label-valid terms; on raw
  syntax the observation relation uses the first matching branch for a repeated label, and
  free variables and unguarded binders such as `mu t. t` have no observation edges, so such
  stuck terms are all related to each other;
* finite binding graphs (`resolve`), and the decision procedure `treeEqB` for the stated
  observation relation `TreeEq` on closed guarded types; `treeEqB` is not a closedness,
  guardedness, or label-validity check;
* the carriers `RecGlobalType` and `RecLocalType` as instances of `RecType`, and the
  embeddings `GlobalType.toRec` and `LocalType.toRec` of the finite types.

Guardedness is checked inside each variable's own binder: a prefix outside the binder does
not guard it, so `mu t. t`, `mu t. mu u. t` and `p -> q : U. mu t. t` are unguarded.
Equality is never decided by a fixed unfolding depth or by agreement on a bounded prefix.

Project-specific, not from the source: the generic carrier, the de Bruijn representation, the
observation system, the graph decision procedure and the theorem statements. This module defines no
projection, transition system or process typing for recursive types; those for the finite
types are in `Multiparty.Projection`, `Multiparty.LTS` and `Multiparty.Typing`. No
progress, fairness, completeness or maximality claim is made.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SessionTypes

/-- Same label set (as sets) of two labelled successor lists. -/
def RecType.Graph.sameLabels {L α β : Type} [DecidableEq L] (branches : List (L × α))
    (branches' : List (L × β)) : Bool :=
  branches.all (fun entry => (List.lookup entry.1 branches').isSome) &&
    branches'.all (fun entry => (List.lookup entry.1 branches).isSome)

/-- Successor pairs of two labelled successor lists: for each left entry whose label
occurs on the right, emit the pair of first values for that label in the two lists. -/
def RecType.Graph.labelPairs {L α β : Type} [DecidableEq L] (branches : List (L × α))
    (branches' : List (L × β)) : List (α × β) :=
  branches.filterMap fun entry =>
    match List.lookup entry.1 branches, List.lookup entry.1 branches' with
    | some next, some next' => some (next, next')
    | _, _ => none

/-- `List.lookup` on a cons entry, as an `if` on the label. -/
theorem lookup_cons_ite' {L α : Type} [DecidableEq L] (label entryLabel : L)
    (value : α) (rest : List (L × α)) :
    List.lookup label ((entryLabel, value) :: rest) =
      if label = entryLabel then some value else List.lookup label rest := by
  by_cases h : label = entryLabel
  · subst h
    simp
  · simp [List.lookup, beq_eq_false_iff_ne.2 h, h]


/-! ## The generic carrier -/

mutual
/-- Recursive type over action heads `A`, choice heads `C` and choice labels `L` (raw syntax;
`Closed` and `Guarded` select the closed guarded ones): inaction, one action, a labelled
choice, a recursion binder (binding index 0 in its body) or a recursion variable. -/
inductive RecType (A C L : Type) where
  | end : RecType A C L
  | act (head : A) (next : RecType A C L) :
    RecType A C L
  | choice (head : C) (branches : RecType.Branches A C L) :
    RecType A C L
  | mu (body : RecType A C L) : RecType A C L
  | var (index : Nat) : RecType A C L
deriving DecidableEq

/-- Ordered association list of labelled recursive continuations. -/
inductive RecType.Branches (A C L : Type) where
  | nil : RecType.Branches A C L
  | cons (label : L) (head : RecType A C L) (tail : RecType.Branches A C L) :
    RecType.Branches A C L
deriving DecidableEq
end

/-- Association-list entries of a recursive branch list, in order. -/
def RecType.Branches.entries {A C L : Type} (branches : RecType.Branches A C L) :
    List (L × RecType A C L) :=
  match branches with
  | .nil => []
  | .cons label head tail => (label, head) :: tail.entries

/-- Labels of a recursive branch list, in order. -/
def RecType.Branches.labels {A C L : Type} (branches : RecType.Branches A C L) :
    List L :=
  branches.entries.map Prod.fst

/-- First match on the raw ordered list, or `none` if absent. -/
def RecType.Branches.lookup {A C L : Type} [DecidableEq L]
    (branches : RecType.Branches A C L) (label : L) : Option (RecType A C L) :=
  match branches with
  | .nil => none
  | .cons entryLabel head tail => if label = entryLabel then some head else tail.lookup label

mutual
/-- Number of syntactic positions (constructor occurrences) of a recursive type. -/
def RecType.nodeCount {A C L : Type} : RecType A C L → Nat
  | .end => 1
  | .act _ next => next.nodeCount + 1
  | .choice _ branches => branches.nodeCount + 1
  | .mu body => body.nodeCount + 1
  | .var _ => 1

/-- Number of syntactic positions of the continuations of a branch list. -/
def RecType.Branches.nodeCount {A C L : Type} : RecType.Branches A C L → Nat
  | .nil => 0
  | .cons _ head tail => head.nodeCount + tail.nodeCount
end

mutual
/-- Every variable is bound when `bound` binders enclose the type. -/
def RecType.closedAt {A C L : Type} : Nat → RecType A C L → Bool
  | _, .end => true
  | bound, .act _ next => next.closedAt bound
  | bound, .choice _ branches => branches.closedAt bound
  | bound, .mu body => body.closedAt (bound + 1)
  | bound, .var index => decide (index < bound)

/-- Every variable of every continuation is bound under `bound` binders. -/
def RecType.Branches.closedAt {A C L : Type} : Nat → RecType.Branches A C L → Bool
  | _, .nil => true
  | bound, .cons _ head tail => head.closedAt bound && tail.closedAt bound
end

/-- A closed recursive type has no free recursion variable. -/
def RecType.Closed {A C L : Type} (G : RecType A C L) : Prop :=
  G.closedAt 0 = true

/-- Closedness of recursive types is decidable by `closedAt`. -/
instance RecType.decidableClosed {A C L : Type} (G : RecType A C L) :
    Decidable G.Closed :=
  inferInstanceAs (Decidable (G.closedAt 0 = true))

mutual
/-- Own-binder guard check. `entered` counts the binders entered since the last action or
choice prefix: an action or a choice resets it to zero, `mu` raises it, and `var index` passes
exactly when `entered ≤ index`, that is when its own binder lies outside that run. This
constrains every bound occurrence; a free variable has an index at least the number of
enclosing binders, so it always passes `guardedAt 0` (`Closed` excludes it). -/
def RecType.guardedAt {A C L : Type} : Nat → RecType A C L → Bool
  | _, .end => true
  | _, .act _ next => next.guardedAt 0
  | _, .choice _ branches => branches.guardedAt
  | entered, .mu body => body.guardedAt (entered + 1)
  | entered, .var index => decide (entered ≤ index)

/-- Own-binder guard check of the continuations of a choice (each starts after a prefix). -/
def RecType.Branches.guardedAt {A C L : Type} : RecType.Branches A C L → Bool
  | .nil => true
  | .cons _ head tail => head.guardedAt 0 && tail.guardedAt
end

/-- Every bound occurrence of a variable is guarded by an action or choice prefix strictly
inside its own binder. Free variables always pass `guardedAt 0`; `Closed` excludes them. -/
def RecType.Guarded {A C L : Type} (G : RecType A C L) : Prop :=
  G.guardedAt 0 = true

/-- Guardedness of recursive types is decidable by `guardedAt`. -/
instance RecType.decidableGuarded {A C L : Type} (G : RecType A C L) :
    Decidable G.Guarded :=
  inferInstanceAs (Decidable (G.guardedAt 0 = true))

mutual
/-- Label validity: every choice has a nonempty branch list with distinct labels. -/
inductive RecType.LabelsValid {A C L : Type} : RecType A C L → Prop where
  | end : RecType.LabelsValid .end
  | act {head : A} {next : RecType A C L} :
    RecType.LabelsValid next →
      RecType.LabelsValid (.act head next)
  | choice {head : C} {branches : RecType.Branches A C L} :
    branches ≠ .nil → RecType.Branches.LabelsValid branches →
      RecType.LabelsValid (.choice head branches)
  | mu {body : RecType A C L} :
    RecType.LabelsValid body → RecType.LabelsValid (.mu body)
  | var {index : Nat} : RecType.LabelsValid (.var index)

/-- Label validity of a branch list: distinct labels and label-valid continuations. -/
inductive RecType.Branches.LabelsValid {A C L : Type} :
    RecType.Branches A C L → Prop where
  | nil : RecType.Branches.LabelsValid .nil
  | cons {label : L} {head : RecType A C L} {tail : RecType.Branches A C L} :
    label ∉ tail.labels → RecType.LabelsValid head →
      RecType.Branches.LabelsValid tail →
        RecType.Branches.LabelsValid (.cons label head tail)
end

mutual
/-- Boolean label-validity checker for recursive types. -/
def RecType.labelsCheck {A C L : Type} [DecidableEq L] : RecType A C L → Bool
  | .end => true
  | .act _ next => next.labelsCheck
  | .choice _ branches =>
    !branches.labels.isEmpty && decide branches.labels.Nodup && branches.labelsCheck
  | .mu body => body.labelsCheck
  | .var _ => true

/-- Boolean label-validity checker for recursive branch lists. -/
def RecType.Branches.labelsCheck {A C L : Type} [DecidableEq L] :
    RecType.Branches A C L → Bool
  | .nil => true
  | .cons label head tail =>
    decide (label ∉ tail.labels) && head.labelsCheck && tail.labelsCheck
end

mutual
/-- Entries of a recursive branch list are nonempty exactly for `cons`. -/
private theorem RecType.Branches.labels_eq_nil_iff {A C L : Type} :
    ∀ (branches : RecType.Branches A C L), branches.labels = [] ↔ branches = .nil
  | .nil => by simp [RecType.Branches.labels, RecType.Branches.entries]
  | .cons _ _ _ => by simp [RecType.Branches.labels, RecType.Branches.entries]
end

/-- Labels of a `cons` branch list. -/
private theorem RecType.Branches.labels_cons {A C L : Type} (label : L)
    (head : RecType A C L) (tail : RecType.Branches A C L) :
    (RecType.Branches.cons label head tail).labels = label :: tail.labels := by
  simp [RecType.Branches.labels, RecType.Branches.entries]

mutual
/-- The Boolean checker decides label validity (term part of the mutual induction). -/
private theorem RecType.labelsCheck_iff_aux {A C L : Type} [DecidableEq L] :
    ∀ (G : RecType A C L), G.labelsCheck = true ↔ G.LabelsValid
  | .end => by simp [RecType.labelsCheck, RecType.LabelsValid.end]
  | .act _ next => by
    rw [show (RecType.act _ next).labelsCheck = next.labelsCheck from rfl,
      RecType.labelsCheck_iff_aux next]
    exact ⟨RecType.LabelsValid.act, fun h => by cases h; assumption⟩
  | .choice _ branches => by
    have ih := RecType.Branches.labelsCheck_iff_aux branches
    have hnodup := RecType.Branches.labels_nodup_of_labelsValid branches
    simp only [RecType.labelsCheck, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨⟨hne, _⟩, hv⟩
      exact RecType.LabelsValid.choice
        (fun h => hne ((RecType.Branches.labels_eq_nil_iff branches).2 h)) hv
    · intro h
      cases h with
      | choice hne hv =>
        exact ⟨⟨fun h => hne ((RecType.Branches.labels_eq_nil_iff branches).1 h),
          hnodup hv⟩, hv⟩
  | .mu body => by
    rw [show (RecType.mu body).labelsCheck = body.labelsCheck from rfl,
      RecType.labelsCheck_iff_aux body]
    exact ⟨RecType.LabelsValid.mu, fun h => by cases h; assumption⟩
  | .var _ => by simp [RecType.labelsCheck, RecType.LabelsValid.var]

/-- The Boolean checker decides label validity (branch part of the mutual induction). -/
private theorem RecType.Branches.labelsCheck_iff_aux {A C L : Type} [DecidableEq L] :
    ∀ (branches : RecType.Branches A C L),
      branches.labelsCheck = true ↔ branches.LabelsValid
  | .nil => by simp [RecType.Branches.labelsCheck, RecType.Branches.LabelsValid.nil]
  | .cons label head tail => by
    have ih := RecType.labelsCheck_iff_aux head
    have ih' := RecType.Branches.labelsCheck_iff_aux tail
    simp only [RecType.Branches.labelsCheck, Bool.and_eq_true, decide_eq_true_eq, ih, ih']
    constructor
    · rintro ⟨⟨hl, hh⟩, ht⟩
      exact RecType.Branches.LabelsValid.cons hl hh ht
    · intro h
      cases h with
      | cons hl hh ht => exact ⟨⟨hl, hh⟩, ht⟩

/-- Label-valid branch lists have distinct labels. -/
theorem RecType.Branches.labels_nodup_of_labelsValid {A C L : Type} :
    ∀ (branches : RecType.Branches A C L), branches.LabelsValid → branches.labels.Nodup
  | .nil, _ => by simp [RecType.Branches.labels, RecType.Branches.entries]
  | .cons label head tail, h => by
    cases h with
    | cons hl _ ht =>
      rw [RecType.Branches.labels_cons]
      exact List.nodup_cons.2 ⟨hl, RecType.Branches.labels_nodup_of_labelsValid tail ht⟩
end

/-- The Boolean checker decides label validity of recursive types. -/
theorem RecType.labelsCheck_iff {A C L : Type} [DecidableEq L] (G : RecType A C L) :
    G.labelsCheck = true ↔ G.LabelsValid := by
  exact RecType.labelsCheck_iff_aux G

mutual
/-- Shift every free index at least `cutoff` up by one. -/
def RecType.liftAt {A C L : Type} : Nat → RecType A C L → RecType A C L
  | _, .end => .end
  | cutoff, .act head next =>
    .act head (next.liftAt cutoff)
  | cutoff, .choice head branches => .choice head (branches.liftAt cutoff)
  | cutoff, .mu body => .mu (body.liftAt (cutoff + 1))
  | cutoff, .var index => if cutoff ≤ index then .var (index + 1) else .var index

/-- Shift every free index at least `cutoff` up by one in each continuation. -/
def RecType.Branches.liftAt {A C L : Type} :
    Nat → RecType.Branches A C L → RecType.Branches A C L
  | _, .nil => .nil
  | cutoff, .cons label head tail => .cons label (head.liftAt cutoff) (tail.liftAt cutoff)
end

mutual
/-- Substitute `value` for index `index`, lifting `value` under binders and lowering the
free indices above `index` (the binder of `index` is removed). -/
def RecType.substAt {A C L : Type} :
    RecType A C L → Nat → RecType A C L → RecType A C L
  | .end, _, _ => .end
  | .act head next, index, value =>
    .act head (next.substAt index value)
  | .choice head branches, index, value =>
    .choice head (branches.substAt index value)
  | .mu body, index, value => .mu (body.substAt (index + 1) (value.liftAt 0))
  | .var other, index, value =>
    if other < index then .var other else if other = index then value else .var (other - 1)

/-- Substitution in every continuation of a branch list. -/
def RecType.Branches.substAt {A C L : Type} :
    RecType.Branches A C L → Nat → RecType A C L → RecType.Branches A C L
  | .nil, _, _ => .nil
  | .cons label head tail, index, value =>
    .cons label (head.substAt index value) (tail.substAt index value)
end

/-- One-step unfolding: `mu body` becomes `body` with `mu body` for index 0; any other type
is unchanged. -/
def RecType.unfold {A C L : Type} : RecType A C L → RecType A C L
  | .mu body => body.substAt 0 (.mu body)
  | other => other

/-- Number of leading `mu` binders. -/
def RecType.leadingMus {A C L : Type} : RecType A C L → Nat
  | .mu body => body.leadingMus + 1
  | _ => 0

/-- Head normal form: unfold once per leading binder. The bound is structural (the number of
leading binders of the presentation), not a chosen fuel. On closed guarded input it exposes
an `end`, action or choice head (`hnf_ne_mu`, `hnf_ne_var`). -/
def RecType.hnf {A C L : Type} (G : RecType A C L) : RecType A C L :=
  RecType.unfold^[G.leadingMus] G

mutual
/-- Closedness is monotone in the number of enclosing binders. -/
theorem RecType.closedAt_mono {A C L : Type} :
    ∀ (G : RecType A C L) (m n : Nat), m ≤ n → G.closedAt m = true →
      G.closedAt n = true
  | .end, _, _, _, _ => rfl
  | .act _ next, m, n, h, hc => RecType.closedAt_mono next m n h hc
  | .choice _ branches, m, n, h, hc => RecType.Branches.closedAt_mono branches m n h hc
  | .mu body, m, n, h, hc => RecType.closedAt_mono body (m + 1) (n + 1) (by omega) hc
  | .var _, _, _, h, hc => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc ⊢
    omega

/-- Closedness of branch lists is monotone in the number of enclosing binders. -/
theorem RecType.Branches.closedAt_mono {A C L : Type} :
    ∀ (branches : RecType.Branches A C L) (m n : Nat), m ≤ n →
      branches.closedAt m = true → branches.closedAt n = true
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, m, n, h, hc => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc ⊢
    exact ⟨RecType.closedAt_mono head m n h hc.1,
      RecType.Branches.closedAt_mono tail m n h hc.2⟩
end

mutual
/-- Shifting does not change a type closed under at most `cutoff` binders. -/
theorem RecType.liftAt_of_closedAt {A C L : Type} :
    ∀ (G : RecType A C L) (bound cutoff : Nat), bound ≤ cutoff →
      G.closedAt bound = true → G.liftAt cutoff = G
  | .end, _, _, _, _ => rfl
  | .act _ next, bound, cutoff, h, hc => by
    rw [show (RecType.act _ next).liftAt cutoff = .act _ (next.liftAt cutoff)
      from rfl, RecType.liftAt_of_closedAt next bound cutoff h hc]
  | .choice _ branches, bound, cutoff, h, hc => by
    rw [show (RecType.choice _ branches).liftAt cutoff =
      .choice _ (branches.liftAt cutoff) from rfl,
      RecType.Branches.liftAt_of_closedAt branches bound cutoff h hc]
  | .mu body, bound, cutoff, h, hc => by
    rw [show (RecType.mu body).liftAt cutoff = .mu (body.liftAt (cutoff + 1)) from rfl,
      RecType.liftAt_of_closedAt body (bound + 1) (cutoff + 1) (by omega) hc]
  | .var index, bound, cutoff, h, hc => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    simp only [RecType.liftAt]
    have h1 : ¬ cutoff ≤ index := by omega
    simp only [h1, ↓reduceIte]

/-- Shifting does not change a branch list closed under at most `cutoff` binders. -/
theorem RecType.Branches.liftAt_of_closedAt {A C L : Type} :
    ∀ (branches : RecType.Branches A C L) (bound cutoff : Nat), bound ≤ cutoff →
      branches.closedAt bound = true → branches.liftAt cutoff = branches
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, bound, cutoff, h, hc => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc
    rw [show (RecType.Branches.cons _ head tail).liftAt cutoff =
      .cons _ (head.liftAt cutoff) (tail.liftAt cutoff) from rfl,
      RecType.liftAt_of_closedAt head bound cutoff h hc.1,
      RecType.Branches.liftAt_of_closedAt tail bound cutoff h hc.2]
end

mutual
/-- Substituting a closed type for index `index` leaves `index` binders to close. -/
private theorem RecType.closedAt_substAt {A C L : Type} :
    ∀ (G : RecType A C L) (index : Nat) (value : RecType A C L),
      G.closedAt (index + 1) = true → value.closedAt 0 = true →
        (G.substAt index value).closedAt index = true
  | .end, _, _, _, _ => rfl
  | .act _ next, index, value, hc, hv =>
    RecType.closedAt_substAt next index value hc hv
  | .choice _ branches, index, value, hc, hv =>
    RecType.Branches.closedAt_substAt branches index value hc hv
  | .mu body, index, value, hc, hv => by
    change (body.substAt (index + 1) (value.liftAt 0)).closedAt (index + 1) = true
    rw [RecType.liftAt_of_closedAt value 0 0 le_rfl hv]
    exact RecType.closedAt_substAt body (index + 1) value hc hv
  | .var other, index, value, hc, hv => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    simp only [RecType.substAt]
    by_cases h1 : other < index
    · simp only [h1, ↓reduceIte]
      simpa [RecType.closedAt] using h1
    · have h2 : other = index := by omega
      subst h2
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact RecType.closedAt_mono value 0 other (Nat.zero_le _) hv

/-- Substitution of a closed type in a branch list. -/
private theorem RecType.Branches.closedAt_substAt {A C L : Type} :
    ∀ (branches : RecType.Branches A C L) (index : Nat) (value : RecType A C L),
      branches.closedAt (index + 1) = true → value.closedAt 0 = true →
        (branches.substAt index value).closedAt index = true
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, index, value, hc, hv => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc
    change (head.substAt index value).closedAt index &&
      (tail.substAt index value).closedAt index = true
    rw [RecType.closedAt_substAt head index value hc.1 hv,
      RecType.Branches.closedAt_substAt tail index value hc.2 hv]
    rfl
end

/-- Unfolding preserves closedness. -/
theorem RecType.closed_unfold {A C L : Type} {G : RecType A C L} (hc : G.Closed) :
    G.unfold.Closed := by
  cases G with
  | mu body => exact RecType.closedAt_substAt body 0 (.mu body) hc hc
  | _ => exact hc

mutual
/-- Guardedness is antitone in the number of binders entered since the last prefix. -/
private theorem RecType.guardedAt_mono {A C L : Type} :
    ∀ (G : RecType A C L) (m n : Nat), m ≤ n → G.guardedAt n = true →
      G.guardedAt m = true
  | .end, _, _, _, _ => rfl
  | .act _ _, _, _, _, hg => hg
  | .choice _ _, _, _, _, hg => hg
  | .mu body, m, n, h, hg => RecType.guardedAt_mono body (m + 1) (n + 1) (by omega) hg
  | .var _, _, _, h, hg => by
    simp only [RecType.guardedAt, decide_eq_true_eq] at hg ⊢
    omega
end

/-- A type closed and guarded under `bound` binders is guarded at every count: no variable
occurs before its first action prefix. -/
private theorem RecType.guardedAt_of_closedAt {A C L : Type} :
    ∀ (G : RecType A C L) (bound : Nat), G.closedAt bound = true →
      G.guardedAt bound = true → ∀ entered, G.guardedAt entered = true
  | .end, _, _, _, _ => rfl
  | .act _ _, _, _, hg, _ => hg
  | .choice _ _, _, _, hg, _ => hg
  | .mu body, bound, hc, hg, entered =>
    RecType.guardedAt_of_closedAt body (bound + 1) hc hg (entered + 1)
  | .var _, _, hc, hg, _ => by
    simp only [RecType.closedAt, RecType.guardedAt, decide_eq_true_eq] at hc hg
    omega

mutual
/-- Substituting a closed type guarded at every count preserves guardedness. -/
private theorem RecType.guardedAt_substAt {A C L : Type} :
    ∀ (G : RecType A C L) (index entered : Nat) (value : RecType A C L),
      G.guardedAt entered = true → G.closedAt (index + 1) = true → value.closedAt 0 = true →
        (∀ m, value.guardedAt m = true) → (G.substAt index value).guardedAt entered = true
  | .end, _, _, _, _, _, _, _ => rfl
  | .act _ next, index, _, value, hg, hc, hv, hvg =>
    RecType.guardedAt_substAt next index 0 value hg hc hv hvg
  | .choice _ branches, index, _, value, hg, hc, hv, hvg =>
    RecType.Branches.guardedAt_substAt branches index value hg hc hv hvg
  | .mu body, index, entered, value, hg, hc, hv, hvg => by
    change (body.substAt (index + 1) (value.liftAt 0)).guardedAt (entered + 1) = true
    rw [RecType.liftAt_of_closedAt value 0 0 le_rfl hv]
    exact RecType.guardedAt_substAt body (index + 1) (entered + 1) value hg hc hv hvg
  | .var other, index, entered, value, hg, hc, _, hvg => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    simp only [RecType.substAt]
    by_cases h1 : other < index
    · simp only [h1, ↓reduceIte]
      exact hg
    · have h2 : other = index := by omega
      subst h2
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact hvg entered

/-- Substitution in a branch list preserves guardedness. -/
private theorem RecType.Branches.guardedAt_substAt {A C L : Type} :
    ∀ (branches : RecType.Branches A C L) (index : Nat) (value : RecType A C L),
      branches.guardedAt = true → branches.closedAt (index + 1) = true →
        value.closedAt 0 = true → (∀ m, value.guardedAt m = true) →
          (branches.substAt index value).guardedAt = true
  | .nil, _, _, _, _, _, _ => rfl
  | .cons _ head tail, index, value, hg, hc, hv, hvg => by
    simp only [RecType.Branches.guardedAt, RecType.Branches.closedAt,
      Bool.and_eq_true] at hg hc
    change (head.substAt index value).guardedAt 0 && (tail.substAt index value).guardedAt = true
    rw [RecType.guardedAt_substAt head index 0 value hg.1 hc.1 hv hvg,
      RecType.Branches.guardedAt_substAt tail index value hg.2 hc.2 hv hvg]
    rfl
end

/-- Unfolding a closed guarded type preserves guardedness. -/
theorem RecType.guarded_unfold {A C L : Type} {G : RecType A C L}
    (hc : G.Closed) (hg : G.Guarded) : G.unfold.Guarded := by
  cases G with
  | mu body =>
    exact RecType.guardedAt_substAt body 0 0 (.mu body)
      (RecType.guardedAt_mono body 0 1 (Nat.zero_le _) hg) hc hc
      (RecType.guardedAt_of_closedAt (.mu body) 0 hc hg)
  | _ => exact hg

mutual
/-- Shifting does not change labels. -/
private theorem RecType.Branches.labels_liftAt {A C L : Type} :
    ∀ (branches : RecType.Branches A C L) (cutoff : Nat),
      (branches.liftAt cutoff).labels = branches.labels
  | .nil, _ => rfl
  | .cons label _ tail, cutoff => by
    change (RecType.Branches.cons label _ (tail.liftAt cutoff)).labels = _
    rw [RecType.Branches.labels_cons, RecType.Branches.labels_cons,
      RecType.Branches.labels_liftAt tail cutoff]
end

mutual
/-- Substitution does not change labels. -/
private theorem RecType.Branches.labels_substAt {A C L : Type} :
    ∀ (branches : RecType.Branches A C L) (index : Nat) (value : RecType A C L),
      (branches.substAt index value).labels = branches.labels
  | .nil, _, _ => rfl
  | .cons label _ tail, index, value => by
    change (RecType.Branches.cons label _ (tail.substAt index value)).labels = _
    rw [RecType.Branches.labels_cons, RecType.Branches.labels_cons,
      RecType.Branches.labels_substAt tail index value]
end

mutual
/-- Shifting preserves label validity. -/
private theorem RecType.labelsValid_liftAt {A C L : Type} :
    ∀ (G : RecType A C L) (cutoff : Nat), G.LabelsValid → (G.liftAt cutoff).LabelsValid
  | .end, _, h => h
  | .act _ next, cutoff, h => by
    cases h with
    | act h => exact RecType.LabelsValid.act (RecType.labelsValid_liftAt next cutoff h)
  | .choice _ branches, cutoff, h => by
    cases h with
    | choice hne h =>
      refine RecType.LabelsValid.choice ?_
        (RecType.Branches.labelsValid_liftAt branches cutoff h)
      cases branches with
      | nil => exact absurd rfl hne
      | cons _ _ _ => exact fun h => by simp [RecType.Branches.liftAt] at h
  | .mu body, cutoff, h => by
    cases h with
    | mu h => exact RecType.LabelsValid.mu (RecType.labelsValid_liftAt body _ h)
  | .var index, cutoff, _ => by
    simp only [RecType.liftAt]
    split <;> exact RecType.LabelsValid.var

/-- Shifting preserves label validity of branch lists. -/
private theorem RecType.Branches.labelsValid_liftAt {A C L : Type} :
    ∀ (branches : RecType.Branches A C L) (cutoff : Nat),
      branches.LabelsValid → (branches.liftAt cutoff).LabelsValid
  | .nil, _, h => h
  | .cons _ head tail, cutoff, h => by
    cases h with
    | cons hl hh ht =>
      exact RecType.Branches.LabelsValid.cons
        (by rw [RecType.Branches.labels_liftAt]; exact hl)
        (RecType.labelsValid_liftAt head cutoff hh)
        (RecType.Branches.labelsValid_liftAt tail cutoff ht)
end

mutual
/-- Substituting a label-valid type preserves label validity. -/
private theorem RecType.labelsValid_substAt {A C L : Type} :
    ∀ (G : RecType A C L) (index : Nat) (value : RecType A C L),
      G.LabelsValid → value.LabelsValid → (G.substAt index value).LabelsValid
  | .end, _, _, h, _ => h
  | .act _ next, index, value, h, hv => by
    cases h with
    | act h =>
      exact RecType.LabelsValid.act (RecType.labelsValid_substAt next index value h hv)
  | .choice _ branches, index, value, h, hv => by
    cases h with
    | choice hne h =>
      refine RecType.LabelsValid.choice ?_
        (RecType.Branches.labelsValid_substAt branches index value h hv)
      cases branches with
      | nil => exact absurd rfl hne
      | cons _ _ _ => exact fun h => by simp [RecType.Branches.substAt] at h
  | .mu body, index, value, h, hv => by
    cases h with
    | mu h =>
      exact RecType.LabelsValid.mu (RecType.labelsValid_substAt body (index + 1)
        (value.liftAt 0) h (RecType.labelsValid_liftAt value 0 hv))
  | .var other, index, value, _, hv => by
    simp only [RecType.substAt]
    split
    · exact RecType.LabelsValid.var
    · split
      · exact hv
      · exact RecType.LabelsValid.var

/-- Substitution in a branch list preserves label validity. -/
private theorem RecType.Branches.labelsValid_substAt {A C L : Type} :
    ∀ (branches : RecType.Branches A C L) (index : Nat) (value : RecType A C L),
      branches.LabelsValid → value.LabelsValid → (branches.substAt index value).LabelsValid
  | .nil, _, _, h, _ => h
  | .cons _ head tail, index, value, h, hv => by
    cases h with
    | cons hl hh ht =>
      exact RecType.Branches.LabelsValid.cons
        (by rw [RecType.Branches.labels_substAt]; exact hl)
        (RecType.labelsValid_substAt head index value hh hv)
        (RecType.Branches.labelsValid_substAt tail index value ht hv)
end

/-- Unfolding preserves label validity. -/
theorem RecType.labelsValid_unfold {A C L : Type} {G : RecType A C L}
    (hl : G.LabelsValid) : G.unfold.LabelsValid := by
  cases G with
  | mu body =>
    cases hl with
    | mu h => exact RecType.labelsValid_substAt body 0 (.mu body) h (.mu h)
  | _ => exact hl

/-- The head normal form of a closed type is closed. -/
theorem RecType.closed_hnf {A C L : Type} {G : RecType A C L} (hc : G.Closed) :
    G.hnf.Closed := by
  unfold RecType.hnf
  generalize G.leadingMus = n
  induction n generalizing G with
  | zero => exact hc
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (RecType.closed_unfold hc)

/-- The head normal form of a closed guarded type is guarded. -/
theorem RecType.guarded_hnf {A C L : Type} {G : RecType A C L}
    (hc : G.Closed) (hg : G.Guarded) : G.hnf.Guarded := by
  unfold RecType.hnf
  generalize G.leadingMus = n
  induction n generalizing G with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (RecType.closed_unfold hc) (RecType.guarded_unfold hc hg)

/-- The leading binder chain of a type does not end in a variable. -/
private def RecType.HeadOk {A C L : Type} : RecType A C L → Prop
  | .mu body => body.HeadOk
  | .var _ => False
  | _ => True

/-- A type closed and guarded under `bound` binders has no variable at the end of its leading
binder chain. -/
private theorem RecType.headOk_of_closedAt {A C L : Type} :
    ∀ (G : RecType A C L) (bound : Nat), G.closedAt bound = true →
      G.guardedAt bound = true → G.HeadOk
  | .end, _, _, _ => trivial
  | .act _ _, _, _, _ => trivial
  | .choice _ _, _, _, _ => trivial
  | .mu body, bound, hc, hg => RecType.headOk_of_closedAt body (bound + 1) hc hg
  | .var _, _, hc, hg => by
    simp only [RecType.closedAt, RecType.guardedAt, decide_eq_true_eq] at hc hg
    omega

/-- Substitution keeps the leading binder chain and its non-variable end. -/
private theorem RecType.headOk_substAt {A C L : Type} :
    ∀ (G : RecType A C L) (index : Nat) (value : RecType A C L), G.HeadOk →
      (G.substAt index value).HeadOk ∧ (G.substAt index value).leadingMus = G.leadingMus
  | .end, _, _, _ => ⟨trivial, rfl⟩
  | .act _ _, _, _, _ => ⟨trivial, rfl⟩
  | .choice _ _, _, _, _ => ⟨trivial, rfl⟩
  | .mu body, index, value, h => by
    obtain ⟨h1, h2⟩ := RecType.headOk_substAt body (index + 1) (value.liftAt 0) h
    exact ⟨h1, by
      change (body.substAt (index + 1) (value.liftAt 0)).leadingMus + 1 = body.leadingMus + 1
      rw [h2]⟩
  | .var _, _, _, h => h.elim

/-- Unfolding along the leading binder chain reaches a head with no leading binder. -/
private theorem RecType.headOk_iterate {A C L : Type} :
    ∀ (n : Nat) (G : RecType A C L), G.HeadOk → G.leadingMus = n →
      (RecType.unfold^[n] G).HeadOk ∧ (RecType.unfold^[n] G).leadingMus = 0
  | 0, _, h, hn => ⟨h, hn⟩
  | n + 1, G, h, hn => by
    cases G with
    | mu body =>
      rw [Function.iterate_succ_apply]
      obtain ⟨h1, h2⟩ := RecType.headOk_substAt body 0 (.mu body) h
      have h1' : (RecType.mu body).unfold.HeadOk := h1
      have h2' : (RecType.mu body).unfold.leadingMus = body.leadingMus := h2
      exact RecType.headOk_iterate n _ h1' (by
        rw [h2']
        simpa [RecType.leadingMus] using hn)
    | _ => simp [RecType.leadingMus] at hn

/-- The head normal form of a closed guarded type has no variable or leading binder. -/
private theorem RecType.hnf_headOk {A C L : Type} {G : RecType A C L}
    (hc : G.Closed) (hg : G.Guarded) : G.hnf.HeadOk ∧ G.hnf.leadingMus = 0 :=
  RecType.headOk_iterate _ G (RecType.headOk_of_closedAt G 0 hc hg) rfl

/-- The head normal form of a closed guarded type is not a binder. -/
theorem RecType.hnf_ne_mu {A C L : Type} {G : RecType A C L}
    (hc : G.Closed) (hg : G.Guarded) (body : RecType A C L) : G.hnf ≠ .mu body := by
  intro h
  have := (RecType.hnf_headOk hc hg).2
  rw [h] at this
  simp [RecType.leadingMus] at this

/-- The head normal form of a closed guarded type is not a variable. -/
theorem RecType.hnf_ne_var {A C L : Type} {G : RecType A C L}
    (hc : G.Closed) (hg : G.Guarded) (index : Nat) : G.hnf ≠ .var index := by
  intro h
  have := (RecType.hnf_headOk hc hg).1
  rw [h] at this
  exact this

/-- Observations of a recursive type: completion, an action, the head of a choice,
or one label of a choice. -/
inductive RecType.Obs (A C L : Type) where
  | done : RecType.Obs A C L
  | act (head : A) : RecType.Obs A C L
  | choiceHead (head : C) : RecType.Obs A C L
  | choice (head : C) (label : L) : RecType.Obs A C L
deriving DecidableEq

/-- Observation edges, read off the head normal form: completion and the head of a choice
are self-loops, an action leads to its continuation, and a label leads to the continuation
that `Branches.lookup` finds for it. -/
inductive RecType.ObsEdge {A C L : Type} [DecidableEq L] :
    RecType A C L → RecType.Obs A C L → RecType A C L → Prop where
  | done {G : RecType A C L} : G.hnf = .end → RecType.ObsEdge G .done G
  | act {G next : RecType A C L} {head : A} :
    G.hnf = .act head next →
      RecType.ObsEdge G (.act head) next
  | choiceHead {G : RecType A C L} {head : C}
    {branches : RecType.Branches A C L} :
    G.hnf = .choice head branches →
      RecType.ObsEdge G (.choiceHead head) G
  | choice {G next : RecType A C L} {head : C}
    {branches : RecType.Branches A C L} {label : L} :
    G.hnf = .choice head branches → branches.lookup label = some next →
      RecType.ObsEdge G (.choice head label) next

/-- The observation system of recursive types as a `Cslib.LTS`. -/
def RecType.obsLTS {A C L : Type} [DecidableEq L] :
    _root_.Cslib.LTS (RecType A C L) (RecType.Obs A C L) :=
  ⟨RecType.ObsEdge⟩

/-- Strong bisimilarity of the observation system `obsLTS` on recursive types. On
closed, guarded, label-valid types this is equality of the regular trees they denote, with
choices compared as label-indexed families (`treeEq_iff_head`). On other terms it is only
this observation relation: a repeated label is observed at its first entry, and free
variables and unguarded binders such as `mu t. t` have no observations, so they are all
related to each other. It is not equality of presentations and not agreement on a bounded
prefix. -/
def RecType.TreeEq {A C L : Type} [DecidableEq L] :
    RecType A C L → RecType A C L → Prop :=
  _root_.Cslib.LTS.HomBisimilarity RecType.obsLTS

/-- Exact correspondence of two heads for a relation on continuations: `end` matches
`end`; actions need equal heads and `R`-related continuations; choices need equal heads
and label sets, with `R` on the two first-match continuations for each label. -/
inductive RecType.HeadMatch {A C L : Type} [DecidableEq L]
    (R : RecType A C L → RecType A C L → Prop) :
    RecType A C L → RecType A C L → Prop where
  | done : RecType.HeadMatch R .end .end
  | act {head : A} {next next' : RecType A C L} :
    R next next' →
      RecType.HeadMatch R (.act head next)
        (.act head next')
  | choice {head : C} {branches branches' : RecType.Branches A C L} :
    (∀ label, label ∈ branches.labels ↔ label ∈ branches'.labels) →
    (∀ label next next', branches.lookup label = some next →
      branches'.lookup label = some next' → R next next') →
      RecType.HeadMatch R (.choice head branches)
        (.choice head branches')

/-- A label found by `lookup` is among the labels. -/
private theorem RecType.Branches.mem_labels_of_lookup {A C L : Type} [DecidableEq L] :
    ∀ (branches : RecType.Branches A C L) (label : L) (next : RecType A C L),
      branches.lookup label = some next → label ∈ branches.labels
  | .nil, _, _, h => by simp [RecType.Branches.lookup] at h
  | .cons entryLabel _ tail, label, next, h => by
    rw [RecType.Branches.labels_cons]
    by_cases hl : label = entryLabel
    · exact List.mem_cons.2 (Or.inl hl)
    · have h' : tail.lookup label = some next := by
        simpa [RecType.Branches.lookup, hl] using h
      exact List.mem_cons.2
        (Or.inr (RecType.Branches.mem_labels_of_lookup tail label next h'))

/-- Every label has a continuation found by `lookup`. -/
private theorem RecType.Branches.lookup_of_mem_labels {A C L : Type} [DecidableEq L] :
    ∀ (branches : RecType.Branches A C L) (label : L), label ∈ branches.labels →
      ∃ next, branches.lookup label = some next
  | .nil, _, h => by simp [RecType.Branches.labels, RecType.Branches.entries] at h
  | .cons entryLabel head tail, label, h => by
    rw [RecType.Branches.labels_cons] at h
    by_cases hl : label = entryLabel
    · exact ⟨head, by simp [RecType.Branches.lookup, hl]⟩
    · obtain ⟨next, hn⟩ := RecType.Branches.lookup_of_mem_labels tail label
        ((List.mem_cons.1 h).resolve_left hl)
      exact ⟨next, by simpa [RecType.Branches.lookup, hl] using hn⟩

/-- Head correspondence is monotone in the relation on continuations. -/
private theorem RecType.HeadMatch.mono {A C L : Type} [DecidableEq L]
    {R R' : RecType A C L → RecType A C L → Prop} (hRR : ∀ G G', R G G' → R' G G')
    {G G' : RecType A C L} (h : RecType.HeadMatch R G G') :
    RecType.HeadMatch R' G G' := by
  cases h with
  | done => exact .done
  | act h => exact .act (hRR _ _ h)
  | choice hl hc =>
    exact .choice hl fun label next next' h1 h2 => hRR _ _ (hc label next next' h1 h2)

/-- Head correspondence for the converse relation. -/
private theorem RecType.HeadMatch.flip {A C L : Type} [DecidableEq L]
    {R : RecType A C L → RecType A C L → Prop} {G G' : RecType A C L}
    (h : RecType.HeadMatch R G G') : RecType.HeadMatch (fun a b => R b a) G' G := by
  cases h with
  | done => exact .done
  | act h => exact .act h
  | choice hl hc =>
    exact .choice (fun label => (hl label).symm)
      fun label next next' h1 h2 => hc label next' next h2 h1

/-- Matching heads let every observation of the first type be answered by the second. -/
private theorem RecType.headMatch_forward {A C L : Type} [DecidableEq L]
    {R : RecType A C L → RecType A C L → Prop} {G G' : RecType A C L}
    (hr : R G G') (hm : RecType.HeadMatch R G.hnf G'.hnf) :
    ∀ obs G₁, RecType.ObsEdge G obs G₁ →
      ∃ G₂, RecType.ObsEdge G' obs G₂ ∧ R G₁ G₂ := by
  intro obs G₁ htr
  cases htr with
  | done h1 =>
    rw [h1] at hm
    generalize h2 : G'.hnf = x at hm
    cases hm with
    | done => exact ⟨G', .done h2, hr⟩
  | act h1 =>
    rw [h1] at hm
    generalize h2 : G'.hnf = x at hm
    cases hm with
    | act h => exact ⟨_, .act h2, h⟩
  | choiceHead h1 =>
    rw [h1] at hm
    generalize h2 : G'.hnf = x at hm
    cases hm with
    | choice _ => exact ⟨G', .choiceHead h2, hr⟩
  | choice h1 hl =>
    rw [h1] at hm
    generalize h2 : G'.hnf = x at hm
    cases hm with
    | choice hlab hcont =>
      obtain ⟨next', hn⟩ := RecType.Branches.lookup_of_mem_labels _ _
        ((hlab _).1 (RecType.Branches.mem_labels_of_lookup _ _ _ hl))
      exact ⟨next', .choice h2 hn, hcont _ _ _ hl hn⟩

/-- A relation whose pairs have matching heads is a bisimulation of the observation system. -/
private theorem RecType.isBisimulation_of_headMatch {A C L : Type} [DecidableEq L]
    {R : RecType A C L → RecType A C L → Prop}
    (hR : ∀ G G', R G G' → RecType.HeadMatch R G.hnf G'.hnf) :
    _root_.Cslib.LTS.IsBisimulation RecType.obsLTS RecType.obsLTS R := by
  intro G G' hr obs
  exact ⟨RecType.headMatch_forward hr (hR G G' hr) obs,
    fun G₂ htr => by
      obtain ⟨G₁, h1, h2⟩ := RecType.headMatch_forward (R := fun a b => R b a) hr
        (RecType.HeadMatch.flip (hR G G' hr)) obs G₂ htr
      exact ⟨G₁, h1, h2⟩⟩

/-- Types with the same head normal form are tree-equal. -/
private theorem RecType.treeEq_of_hnf_eq {A C L : Type} [DecidableEq L]
    {G G' : RecType A C L} (h : G.hnf = G'.hnf) : G.TreeEq G' := by
  refine ⟨fun a b => a.hnf = b.hnf, h, ?_⟩
  have fwd : ∀ (a b : RecType A C L), a.hnf = b.hnf → ∀ obs a',
      RecType.ObsEdge a obs a' →
        ∃ b', RecType.ObsEdge b obs b' ∧ a'.hnf = b'.hnf := by
    intro a b hab obs a' htr
    cases htr with
    | done h1 => exact ⟨b, .done (hab ▸ h1), hab⟩
    | act h1 => exact ⟨a', .act (hab ▸ h1), rfl⟩
    | choiceHead h1 => exact ⟨b, .choiceHead (hab ▸ h1), hab⟩
    | choice h1 hl => exact ⟨a', .choice (hab ▸ h1) hl, rfl⟩
  intro a b hab obs
  exact ⟨fwd a b hab obs, fun b' htr => by
    obtain ⟨a', h1, h2⟩ := fwd b a hab.symm obs b' htr
    exact ⟨a', h1, h2.symm⟩⟩

/-- The head normal form of a closed guarded type is a completion, an action or a choice. -/
theorem RecType.hnf_cases {A C L : Type} {G : RecType A C L}
    (hc : G.Closed) (hg : G.Guarded) :
    G.hnf = .end ∨ (∃ head next, G.hnf = .act head next) ∨
      ∃ head branches, G.hnf = .choice head branches := by
  have h1 := RecType.hnf_ne_mu hc hg
  have h2 := RecType.hnf_ne_var hc hg
  generalize G.hnf = x at h1 h2 ⊢
  cases x with
  | «end» => exact Or.inl rfl
  | act hd n => exact Or.inr (Or.inl ⟨hd, n, rfl⟩)
  | choice ch b => exact Or.inr (Or.inr ⟨ch, b, rfl⟩)
  | mu body => exact absurd rfl (h1 body)
  | var i => exact absurd rfl (h2 i)

/-- Regular-tree equality is reflexive. -/
theorem RecType.TreeEq.refl {A C L : Type} [DecidableEq L] (G : RecType A C L) :
    G.TreeEq G := by
  exact _root_.Cslib.LTS.HomBisimilarity.refl G

/-- Regular-tree equality is symmetric. -/
theorem RecType.TreeEq.symm {A C L : Type} [DecidableEq L] {G G' : RecType A C L}
    (h : G.TreeEq G') : G'.TreeEq G := by
  exact _root_.Cslib.LTS.Bisimilarity.symm h

/-- Regular-tree equality is transitive. -/
theorem RecType.TreeEq.trans {A C L : Type} [DecidableEq L]
    {G G' G'' : RecType A C L} (h : G.TreeEq G') (h' : G'.TreeEq G'') :
    G.TreeEq G'' := by
  exact _root_.Cslib.LTS.Bisimilarity.trans h h'

/-- Regular-tree equality is an equivalence relation. -/
theorem RecType.treeEq_equivalence {A C L : Type} [DecidableEq L] :
    Equivalence (RecType.TreeEq (A := A) (C := C) (L := L)) := by
  exact ⟨RecType.TreeEq.refl, RecType.TreeEq.symm, RecType.TreeEq.trans⟩

/-- Coinduction: a relation whose related types have matching head normal forms is contained
in regular-tree equality. -/
theorem RecType.TreeEq.coind {A C L : Type} [DecidableEq L]
    {R : RecType A C L → RecType A C L → Prop}
    (hR : ∀ G G', R G G' → RecType.HeadMatch R G.hnf G'.hnf)
    {G G' : RecType A C L} (h : R G G') : G.TreeEq G' := by
  exact ⟨R, h, RecType.isBisimulation_of_headMatch hR⟩

/-- Two recursive types whose head normal forms match, with tree-equal continuations, are
tree-equal. Unlike `RecType.treeEq_iff_head`, this direction needs no closedness or
guardedness. -/
theorem RecType.treeEq_of_headMatch {A C L : Type} [DecidableEq L] {G G' : RecType A C L}
    (hm : RecType.HeadMatch RecType.TreeEq G.hnf G'.hnf) : G.TreeEq G' := by
  refine ⟨fun a b => (a = G ∧ b = G') ∨ a.TreeEq b, Or.inl ⟨rfl, rfl⟩, ?_⟩
  have hm' : RecType.HeadMatch (fun a b => (a = G ∧ b = G') ∨ a.TreeEq b) G.hnf G'.hnf :=
    RecType.HeadMatch.mono (fun _ _ h => Or.inr h) hm
  intro a b hab obs
  rcases hab with ⟨rfl, rfl⟩ | hab
  · exact ⟨RecType.headMatch_forward (Or.inl ⟨rfl, rfl⟩) hm' obs, fun b' htr => by
      obtain ⟨a', h1, h2⟩ := RecType.headMatch_forward
        (R := fun x y => (y = a ∧ x = b) ∨ y.TreeEq x) (Or.inl ⟨rfl, rfl⟩)
        (RecType.HeadMatch.flip hm') obs b' htr
      exact ⟨a', h1, h2⟩⟩
  · exact ⟨fun a' htr => by
      obtain ⟨b', h1, h2⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hab htr
      exact ⟨b', h1, Or.inr h2⟩, fun b' htr => by
      obtain ⟨a', h1, h2⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd hab htr
      exact ⟨a', h1, Or.inr h2⟩⟩

/-- On closed guarded types, regular-tree equality is exactly head correspondence with
tree-equal continuations. -/
theorem RecType.treeEq_iff_head {A C L : Type} [DecidableEq L]
    {G G' : RecType A C L} (hc : G.Closed) (hg : G.Guarded) (hc' : G'.Closed)
    (hg' : G'.Guarded) :
    G.TreeEq G' ↔ RecType.HeadMatch RecType.TreeEq G.hnf G'.hnf := by
  constructor
  · intro h
    have fwd : ∀ obs G₁, RecType.ObsEdge G obs G₁ →
        ∃ G₂, RecType.ObsEdge G' obs G₂ ∧ G₁.TreeEq G₂ :=
      fun obs G₁ htr => _root_.Cslib.LTS.Bisimilarity.follow_fst h htr
    have bwd : ∀ obs G₂, RecType.ObsEdge G' obs G₂ →
        ∃ G₁, RecType.ObsEdge G obs G₁ ∧ G₁.TreeEq G₂ :=
      fun obs G₂ htr => _root_.Cslib.LTS.Bisimilarity.follow_snd h htr
    rcases RecType.hnf_cases hc hg with hG | ⟨hd, n, hG⟩ | ⟨ch, b, hG⟩ <;>
      rcases RecType.hnf_cases hc' hg' with hG' | ⟨hd', n', hG'⟩ | ⟨ch', b', hG'⟩
    · rw [hG, hG']
      exact .done
    · obtain ⟨_, htr, _⟩ := fwd _ _ (.done hG)
      cases htr with
      | done h2 => rw [hG'] at h2; cases h2
    · obtain ⟨_, htr, _⟩ := fwd _ _ (.done hG)
      cases htr with
      | done h2 => rw [hG'] at h2; cases h2
    · obtain ⟨_, htr, _⟩ := fwd _ _ (.act hG)
      cases htr with
      | act h2 => rw [hG'] at h2; cases h2
    · obtain ⟨n₂, htr, hn⟩ := fwd _ _ (.act hG)
      cases htr with
      | act h2 =>
        rw [hG'] at h2
        simp only [RecType.act.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        rw [hG, hG']
        exact .act hn
    · obtain ⟨_, htr, _⟩ := fwd _ _ (.act hG)
      cases htr with
      | act h2 => rw [hG'] at h2; cases h2
    · obtain ⟨_, htr, _⟩ := fwd _ _ (.choiceHead hG)
      cases htr with
      | choiceHead h2 => rw [hG'] at h2; cases h2
    · obtain ⟨_, htr, _⟩ := fwd _ _ (.choiceHead hG)
      cases htr with
      | choiceHead h2 => rw [hG'] at h2; cases h2
    · obtain ⟨_, htr, _⟩ := fwd _ _ (.choiceHead hG)
      cases htr with
      | choiceHead h2 =>
        rw [hG'] at h2
        simp only [RecType.choice.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        rw [hG, hG']
        refine .choice (fun label => ⟨fun hl => ?_, fun hl => ?_⟩) fun label next next' h1 h2 => ?_
        · obtain ⟨next, hn⟩ := RecType.Branches.lookup_of_mem_labels _ _ hl
          obtain ⟨_, htr, _⟩ := fwd _ _ (.choice hG hn)
          cases htr with
          | choice h3 h4 =>
            rw [hG'] at h3
            simp only [RecType.choice.injEq] at h3
            obtain ⟨-, rfl⟩ := h3
            exact RecType.Branches.mem_labels_of_lookup _ _ _ h4
        · obtain ⟨next', hn⟩ := RecType.Branches.lookup_of_mem_labels _ _ hl
          obtain ⟨_, htr, _⟩ := bwd _ _ (.choice hG' hn)
          cases htr with
          | choice h3 h4 =>
            rw [hG] at h3
            simp only [RecType.choice.injEq] at h3
            obtain ⟨-, rfl⟩ := h3
            exact RecType.Branches.mem_labels_of_lookup _ _ _ h4
        · obtain ⟨_, htr, hn⟩ := fwd _ _ (.choice hG h1)
          cases htr with
          | choice h3 h4 =>
            rw [hG'] at h3
            simp only [RecType.choice.injEq] at h3
            obtain ⟨-, rfl⟩ := h3
            rw [h2] at h4
            cases h4
            exact hn
  · exact RecType.treeEq_of_headMatch

/-- For a closed guarded type, folding and unfolding denote the same tree. -/
theorem RecType.treeEq_unfold {A C L : Type} [DecidableEq L] {G : RecType A C L}
    (hc : G.Closed) (hg : G.Guarded) : G.TreeEq G.unfold := by
  cases G with
  | mu body =>
    apply RecType.treeEq_of_hnf_eq
    obtain ⟨-, h2⟩ := RecType.headOk_substAt body 0 (.mu body)
      (RecType.headOk_of_closedAt (.mu body) 0 hc hg)
    have h2' : (RecType.mu body).unfold.leadingMus = body.leadingMus := h2
    unfold RecType.hnf
    rw [h2']
    exact Function.iterate_succ_apply _ _ _
  | _ => exact RecType.TreeEq.refl _

/-- A closed guarded type and its head normal form denote the same tree. -/
theorem RecType.treeEq_hnf {A C L : Type} [DecidableEq L] {G : RecType A C L}
    (hc : G.Closed) (hg : G.Guarded) : G.TreeEq G.hnf := by
  apply RecType.treeEq_of_hnf_eq
  change G.hnf = RecType.unfold^[G.hnf.leadingMus] G.hnf
  rw [(RecType.hnf_headOk hc hg).2]
  rfl

/-! ## Binding graphs and the decision of `TreeEq` -/

/-- A node of a binding graph with successors of type `I`: completion, an action, a
choice with labelled successors, or an alias (a resolved binder or variable). -/
inductive RecType.Node (A C L I : Type) where
  | end : RecType.Node A C L I
  | act (head : A) (next : I) : RecType.Node A C L I
  | choice (head : C) (branches : List (L × I)) : RecType.Node A C L I
  | alias (target : I) : RecType.Node A C L I
deriving DecidableEq

/-- Rename the successors of a node. -/
def RecType.Node.map {A C L I J : Type} (f : I → J) :
    RecType.Node A C L I → RecType.Node A C L J
  | .end => .end
  | .act head next => .act head (f next)
  | .choice head branches =>
    .choice head (branches.map fun entry => (entry.1, f entry.2))
  | .alias target => .alias (f target)

/-- A finite binding graph: nodes indexed by `Fin size`, and a root. -/
structure RecType.Graph (A C L : Type) where
  /-- Number of nodes. -/
  size : Nat
  /-- The node the type starts at. -/
  root : Fin size
  /-- The nodes. -/
  node : Fin size → RecType.Node A C L (Fin size)

/-- Successor positions of the continuations of a branch list whose first continuation
starts at position `start`. -/
def RecType.branchTargets {A C L : Type} :
    Nat → List (L × RecType A C L) → List (L × Nat)
  | _, [] => []
  | start, (label, head) :: rest =>
    (label, start) :: RecType.branchTargets (start + head.nodeCount) rest

mutual
/-- Nodes of the positions of a type in pre-order, starting at position `start`; `binders`
lists the positions of the enclosing binders, innermost first. A binder is an alias of its
body; a variable is an alias of its binder (a free variable aliases itself). -/
def RecType.rawNodes {A C L : Type} :
    List Nat → Nat → RecType A C L → List (RecType.Node A C L Nat)
  | _, _, .end => [.end]
  | binders, start, .act head next =>
    .act head (start + 1) :: next.rawNodes binders (start + 1)
  | binders, start, .choice head branches =>
    .choice head (RecType.branchTargets (start + 1) branches.entries) ::
      branches.rawNodes binders (start + 1)
  | binders, start, .mu body => .alias (start + 1) :: body.rawNodes (start :: binders) (start + 1)
  | binders, start, .var index => [.alias (binders.getD index start)]

/-- Nodes of the continuations of a branch list, each after the previous one. -/
def RecType.Branches.rawNodes {A C L : Type} :
    List Nat → Nat → RecType.Branches A C L → List (RecType.Node A C L Nat)
  | _, _, .nil => []
  | binders, start, .cons _ head tail =>
    head.rawNodes binders start ++ tail.rawNodes binders (start + head.nodeCount)
end

/-- A type has at least one position. -/
theorem RecType.nodeCount_pos {A C L : Type} (G : RecType A C L) :
    0 < G.nodeCount := by
  cases G <;> simp [RecType.nodeCount]

/-- The binding graph of a type: one node per syntactic position, root at position 0.
Successor numbers are read modulo the size, which never changes them (each is a position of
the type). -/
def RecType.resolve {A C L : Type} (G : RecType A C L) : RecType.Graph A C L :=
  let raw := G.rawNodes [] 0
  { size := G.nodeCount
    root := ⟨0, G.nodeCount_pos⟩
    node := fun position =>
      ((raw[position.val]?).getD .end).map fun index =>
        ⟨index % G.nodeCount, Nat.mod_lt index G.nodeCount_pos⟩ }

/-- Follow aliases for at most `fuel` steps; `none` on an alias cycle. -/
def RecType.Graph.follow {A C L : Type} (graph : RecType.Graph A C L) :
    Nat → Fin graph.size → Option (RecType.Node A C L (Fin graph.size))
  | 0, _ => none
  | fuel + 1, position =>
    match graph.node position with
    | .alias target => graph.follow fuel target
    | other => some other

/-- The first non-alias node reached from a node; at most `size` aliases are followed, which
reaches it whenever no alias cycle intervenes. -/
def RecType.Graph.head {A C L : Type} (graph : RecType.Graph A C L)
    (position : Fin graph.size) : Option (RecType.Node A C L (Fin graph.size)) :=
  graph.follow graph.size position

/-- Observation edges of a binding graph, as `ObsEdge` reads them off a type. -/
inductive RecType.Graph.Edge {A C L : Type} [DecidableEq L]
    (graph : RecType.Graph A C L) :
    Fin graph.size → RecType.Obs A C L → Fin graph.size → Prop where
  | done {position : Fin graph.size} :
    graph.head position = some .end → RecType.Graph.Edge graph position .done position
  | act {position next : Fin graph.size} {head : A} :
    graph.head position = some (.act head next) →
      RecType.Graph.Edge graph position (.act head) next
  | choiceHead {position : Fin graph.size} {head : C}
    {branches : List (L × Fin graph.size)} :
    graph.head position = some (.choice head branches) →
      RecType.Graph.Edge graph position (.choiceHead head) position
  | choice {position next : Fin graph.size} {head : C}
    {branches : List (L × Fin graph.size)} {label : L} :
    graph.head position = some (.choice head branches) →
      List.lookup label branches = some next →
        RecType.Graph.Edge graph position (.choice head label) next

/-- The observation system of a binding graph as a `Cslib.LTS`. -/
def RecType.Graph.obsLTS {A C L : Type} [DecidableEq L]
    (graph : RecType.Graph A C L) :
    _root_.Cslib.LTS (Fin graph.size) (RecType.Obs A C L) :=
  ⟨graph.Edge⟩

mutual
/-- Simultaneous substitution of closed types for the free indices (index `depth + j` becomes
`env[j]`); bound indices below `depth` are kept. -/
def RecType.substEnv {A C L : Type} :
    Nat → List (RecType A C L) → RecType A C L → RecType A C L
  | _, _, .end => .end
  | depth, env, .act head next =>
    .act head (RecType.substEnv depth env next)
  | depth, env, .choice head branches =>
    .choice head (RecType.Branches.substEnv depth env branches)
  | depth, env, .mu body => .mu (RecType.substEnv (depth + 1) env body)
  | depth, env, .var index =>
    if index < depth then .var index else env.getD (index - depth) (.var index)

/-- Simultaneous substitution in every continuation of a branch list. -/
def RecType.Branches.substEnv {A C L : Type} :
    Nat → List (RecType A C L) → RecType.Branches A C L →
      RecType.Branches A C L
  | _, _, .nil => .nil
  | depth, env, .cons label head tail =>
    .cons label (RecType.substEnv depth env head)
      (RecType.Branches.substEnv depth env tail)
end

mutual
/-- The closed types denoted by the positions of a type in pre-order, under the closed types
`env` of the enclosing binders (innermost first); they mirror `rawNodes`. -/
private def RecType.closures {A C L : Type} :
    List (RecType A C L) → RecType A C L → List (RecType A C L)
  | _, .end => [.end]
  | env, .act head next =>
    .act head (RecType.substEnv 0 env next) ::
      RecType.closures env next
  | env, .choice head branches =>
    .choice head (RecType.Branches.substEnv 0 env branches) ::
      RecType.Branches.closures env branches
  | env, .mu body =>
    .mu (RecType.substEnv 1 env body) ::
      RecType.closures (.mu (RecType.substEnv 1 env body) :: env) body
  | env, .var index => [env.getD index (.var index)]

/-- The closed types denoted by the positions of the continuations of a branch list. -/
private def RecType.Branches.closures {A C L : Type} :
    List (RecType A C L) → RecType.Branches A C L → List (RecType A C L)
  | _, .nil => []
  | env, .cons _ head tail =>
    RecType.closures env head ++ RecType.Branches.closures env tail
end

mutual
/-- One closure per position. -/
private theorem RecType.length_closures {A C L : Type} :
    ∀ (env : List (RecType A C L)) (G : RecType A C L),
      (RecType.closures env G).length = G.nodeCount
  | _, .end => rfl
  | env, .act _ next => by
    simp [RecType.closures, RecType.nodeCount, RecType.length_closures env next]
  | env, .choice _ branches => by
    simp [RecType.closures, RecType.nodeCount,
      RecType.Branches.length_closures env branches]
  | env, .mu body => by
    simp [RecType.closures, RecType.nodeCount, RecType.length_closures _ body]
  | _, .var _ => rfl

/-- One closure per position of a branch list. -/
private theorem RecType.Branches.length_closures {A C L : Type} :
    ∀ (env : List (RecType A C L)) (branches : RecType.Branches A C L),
      (RecType.Branches.closures env branches).length = branches.nodeCount
  | _, .nil => rfl
  | env, .cons _ head tail => by
    simp [RecType.Branches.closures, RecType.Branches.nodeCount,
      RecType.length_closures env head, RecType.Branches.length_closures env tail]
end

mutual
/-- One raw node per position. -/
private theorem RecType.length_rawNodes {A C L : Type} :
    ∀ (binders : List Nat) (start : Nat) (G : RecType A C L),
      (G.rawNodes binders start).length = G.nodeCount
  | _, _, .end => rfl
  | binders, start, .act _ next => by
    simp [RecType.rawNodes, RecType.nodeCount,
      RecType.length_rawNodes binders _ next]
  | binders, start, .choice _ branches => by
    simp [RecType.rawNodes, RecType.nodeCount,
      RecType.Branches.length_rawNodes binders _ branches]
  | binders, start, .mu body => by
    simp [RecType.rawNodes, RecType.nodeCount,
      RecType.length_rawNodes _ _ body]
  | _, _, .var _ => rfl

/-- One raw node per position of a branch list. -/
private theorem RecType.Branches.length_rawNodes {A C L : Type} :
    ∀ (binders : List Nat) (start : Nat) (branches : RecType.Branches A C L),
      (branches.rawNodes binders start).length = branches.nodeCount
  | _, _, .nil => rfl
  | binders, start, .cons _ head tail => by
    simp [RecType.Branches.rawNodes, RecType.Branches.nodeCount,
      RecType.length_rawNodes binders start head,
      RecType.Branches.length_rawNodes binders _ tail]
end

/-- The first closure is the substituted type itself. -/
private theorem RecType.closures_head {A C L : Type} (env : List (RecType A C L))
    (G : RecType A C L) :
    (RecType.closures env G)[0]? = some (RecType.substEnv 0 env G) := by
  cases G <;> simp [RecType.closures, RecType.substEnv]

/-- A branch list has at most as many entries as positions. -/
private theorem RecType.Branches.length_entries_le {A C L : Type} :
    ∀ (branches : RecType.Branches A C L), branches.entries.length ≤ branches.nodeCount
  | .nil => le_rfl
  | .cons _ head tail => by
    have h1 := RecType.Branches.length_entries_le tail
    have h2 := head.nodeCount_pos
    simp only [RecType.Branches.entries, RecType.Branches.nodeCount,
      List.length_cons]
    omega

mutual
/-- Substitution of closed types closes the free indices. -/
theorem RecType.closedAt_substEnv {A C L : Type} :
    ∀ (G : RecType A C L) (depth : Nat) (env : List (RecType A C L)),
      G.closedAt (depth + env.length) = true → (∀ w ∈ env, w.closedAt 0 = true) →
        (RecType.substEnv depth env G).closedAt depth = true
  | .end, _, _, _, _ => rfl
  | .act _ next, depth, env, hc, he =>
    RecType.closedAt_substEnv next depth env hc he
  | .choice _ branches, depth, env, hc, he =>
    RecType.Branches.closedAt_substEnv branches depth env hc he
  | .mu body, depth, env, hc, he =>
    RecType.closedAt_substEnv body (depth + 1) env (by
      have : depth + 1 + env.length = depth + env.length + 1 := by omega
      rw [this]
      exact hc) he
  | .var index, depth, env, hc, he => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    simp only [RecType.substEnv]
    by_cases h1 : index < depth
    · simp only [h1, ↓reduceIte, RecType.closedAt, decide_eq_true_eq]
    · simp only [h1, ↓reduceIte]
      have h2 : index - depth < env.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      exact RecType.closedAt_mono _ 0 depth (Nat.zero_le _)
        (he _ (List.getElem_mem h2))

/-- Substitution of closed types in a branch list. -/
theorem RecType.Branches.closedAt_substEnv {A C L : Type} :
    ∀ (branches : RecType.Branches A C L) (depth : Nat) (env : List (RecType A C L)),
      branches.closedAt (depth + env.length) = true → (∀ w ∈ env, w.closedAt 0 = true) →
        (RecType.Branches.substEnv depth env branches).closedAt depth = true
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, depth, env, hc, he => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecType.Branches.substEnv, RecType.Branches.closedAt,
      Bool.and_eq_true]
    exact ⟨RecType.closedAt_substEnv head depth env hc.1 he,
      RecType.Branches.closedAt_substEnv tail depth env hc.2 he⟩
end

mutual
/-- Substitution of closed types guarded at every count preserves guardedness. -/
private theorem RecType.guardedAt_substEnv {A C L : Type} :
    ∀ (G : RecType A C L) (depth entered : Nat) (env : List (RecType A C L)),
      G.guardedAt entered = true → G.closedAt (depth + env.length) = true →
        (∀ w ∈ env, ∀ m, w.guardedAt m = true) →
          (RecType.substEnv depth env G).guardedAt entered = true
  | .end, _, _, _, _, _, _ => rfl
  | .act _ next, depth, _, env, hg, hc, he =>
    RecType.guardedAt_substEnv next depth 0 env hg hc he
  | .choice _ branches, depth, _, env, hg, hc, he =>
    RecType.Branches.guardedAt_substEnv branches depth env hg hc he
  | .mu body, depth, entered, env, hg, hc, he =>
    RecType.guardedAt_substEnv body (depth + 1) (entered + 1) env hg (by
      have : depth + 1 + env.length = depth + env.length + 1 := by omega
      rw [this]
      exact hc) he
  | .var index, depth, entered, env, hg, hc, he => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    simp only [RecType.substEnv]
    by_cases h1 : index < depth
    · simp only [h1, ↓reduceIte]
      exact hg
    · simp only [h1, ↓reduceIte]
      have h2 : index - depth < env.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      exact he _ (List.getElem_mem h2) entered

/-- Substitution in a branch list preserves guardedness. -/
private theorem RecType.Branches.guardedAt_substEnv {A C L : Type} :
    ∀ (branches : RecType.Branches A C L) (depth : Nat) (env : List (RecType A C L)),
      branches.guardedAt = true → branches.closedAt (depth + env.length) = true →
        (∀ w ∈ env, ∀ m, w.guardedAt m = true) →
          (RecType.Branches.substEnv depth env branches).guardedAt = true
  | .nil, _, _, _, _, _ => rfl
  | .cons _ head tail, depth, env, hg, hc, he => by
    simp only [RecType.Branches.guardedAt, RecType.Branches.closedAt,
      Bool.and_eq_true] at hg hc
    simp only [RecType.Branches.substEnv, RecType.Branches.guardedAt,
      Bool.and_eq_true]
    exact ⟨RecType.guardedAt_substEnv head depth 0 env hg.1 hc.1 he,
      RecType.Branches.guardedAt_substEnv tail depth env hg.2 hc.2 he⟩
end

mutual
/-- Substitution does not change a type with no free index at or above `index`. -/
theorem RecType.substAt_of_closedAt {A C L : Type} :
    ∀ (G : RecType A C L) (bound index : Nat) (value : RecType A C L),
      G.closedAt bound = true → bound ≤ index → G.substAt index value = G
  | .end, _, _, _, _, _ => rfl
  | .act _ next, bound, index, value, hc, h => by
    simp only [RecType.substAt, RecType.substAt_of_closedAt next bound index value hc h]
  | .choice _ branches, bound, index, value, hc, h => by
    simp only [RecType.substAt,
      RecType.Branches.substAt_of_closedAt branches bound index value hc h]
  | .mu body, bound, index, value, hc, h => by
    simp only [RecType.substAt,
      RecType.substAt_of_closedAt body (bound + 1) (index + 1) _ hc (by omega)]
  | .var other, bound, index, value, hc, h => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    have h1 : other < index := by omega
    simp only [RecType.substAt, h1, ↓reduceIte]

/-- Substitution does not change a closed branch list. -/
theorem RecType.Branches.substAt_of_closedAt {A C L : Type} :
    ∀ (branches : RecType.Branches A C L) (bound index : Nat) (value : RecType A C L),
      branches.closedAt bound = true → bound ≤ index → branches.substAt index value = branches
  | .nil, _, _, _, _, _ => rfl
  | .cons _ head tail, bound, index, value, hc, h => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecType.Branches.substAt,
      RecType.substAt_of_closedAt head bound index value hc.1 h,
      RecType.Branches.substAt_of_closedAt tail bound index value hc.2 h]
end

mutual
/-- Substituting for the innermost free index after a simultaneous substitution of the outer
ones is the simultaneous substitution of all of them. -/
theorem RecType.substAt_substEnv {A C L : Type} :
    ∀ (G : RecType A C L) (depth : Nat) (value : RecType A C L)
      (env : List (RecType A C L)),
      G.closedAt (depth + 1 + env.length) = true → value.closedAt 0 = true →
        (∀ w ∈ env, w.closedAt 0 = true) →
          (RecType.substEnv (depth + 1) env G).substAt depth value =
            RecType.substEnv depth (value :: env) G
  | .end, _, _, _, _, _, _ => rfl
  | .act _ next, depth, value, env, hc, hv, he => by
    simp only [RecType.substEnv, RecType.substAt,
      RecType.substAt_substEnv next depth value env hc hv he]
  | .choice _ branches, depth, value, env, hc, hv, he => by
    simp only [RecType.substEnv, RecType.substAt,
      RecType.Branches.substAt_substEnv branches depth value env hc hv he]
  | .mu body, depth, value, env, hc, hv, he => by
    simp only [RecType.substEnv, RecType.substAt,
      RecType.liftAt_of_closedAt value 0 0 le_rfl hv]
    rw [RecType.substAt_substEnv body (depth + 1) value env (by
      have : depth + 1 + 1 + env.length = depth + 1 + env.length + 1 := by omega
      rw [this]
      exact hc) hv he]
  | .var index, depth, value, env, hc, hv, he => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    simp only [RecType.substEnv]
    by_cases h1 : index < depth
    · have h2 : index < depth + 1 := by omega
      simp only [h2, h1, ↓reduceIte, RecType.substAt]
    · by_cases h2 : index = depth
      · subst h2
        simp [RecType.substAt]
      · have h3 : ¬ index < depth + 1 := by omega
        have h4 : index - (depth + 1) < env.length := by omega
        have h5 : index - depth = index - (depth + 1) + 1 := by omega
        simp only [h3, h1, ↓reduceIte, h5]
        rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4,
          Option.getD_some]
        exact RecType.substAt_of_closedAt _ 0 depth value
          (he _ (List.getElem_mem h4)) (Nat.zero_le _)

/-- The same composition for a branch list. -/
theorem RecType.Branches.substAt_substEnv {A C L : Type} :
    ∀ (branches : RecType.Branches A C L) (depth : Nat) (value : RecType A C L)
      (env : List (RecType A C L)),
      branches.closedAt (depth + 1 + env.length) = true → value.closedAt 0 = true →
        (∀ w ∈ env, w.closedAt 0 = true) →
          (RecType.Branches.substEnv (depth + 1) env branches).substAt depth value =
            RecType.Branches.substEnv depth (value :: env) branches
  | .nil, _, _, _, _, _, _ => rfl
  | .cons _ head tail, depth, value, env, hc, hv, he => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecType.Branches.substEnv, RecType.Branches.substAt,
      RecType.substAt_substEnv head depth value env hc.1 hv he,
      RecType.Branches.substAt_substEnv tail depth value env hc.2 hv he]
end

mutual
/-- Substituting an empty environment does not change a type with no free index. -/
theorem RecType.substEnv_nil {A C L : Type} :
    ∀ (G : RecType A C L) (depth : Nat), G.closedAt depth = true →
      RecType.substEnv depth [] G = G
  | .end, _, _ => rfl
  | .act _ next, depth, hc => by
    simp only [RecType.substEnv, RecType.substEnv_nil next depth hc]
  | .choice _ branches, depth, hc => by
    simp only [RecType.substEnv, RecType.Branches.substEnv_nil branches depth hc]
  | .mu body, depth, hc => by
    simp only [RecType.substEnv, RecType.substEnv_nil body (depth + 1) hc]
  | .var index, depth, hc => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    simp only [RecType.substEnv, hc, ↓reduceIte]

/-- Substituting an empty environment in a branch list. -/
theorem RecType.Branches.substEnv_nil {A C L : Type} :
    ∀ (branches : RecType.Branches A C L) (depth : Nat), branches.closedAt depth = true →
      RecType.Branches.substEnv depth [] branches = branches
  | .nil, _, _ => rfl
  | .cons _ head tail, depth, hc => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecType.Branches.substEnv, RecType.substEnv_nil head depth hc.1,
      RecType.Branches.substEnv_nil tail depth hc.2]
end

/-- Continuations of a closure branch list against the labelled successor positions of a raw
choice node, entry by entry. -/
private def RecType.BranchCorr {A C L : Type} (cl : List (RecType A C L)) :
    RecType.Branches A C L → List (L × Nat) → Prop
  | .nil, [] => True
  | .cons label head tail, (label', target) :: rest =>
    label = label' ∧ cl[target]? = some head ∧ RecType.BranchCorr cl tail rest
  | _, _ => False

/-- The meaning of one raw node against the closure list: the closure at the position is closed
and guarded, and the node's successors carry the closures of its continuations. -/
private def RecType.NodeOk {A C L : Type} (raw : List (RecType.Node A C L Nat))
    (cl : List (RecType A C L)) (position : Nat) : Prop :=
  ∃ c, cl[position]? = some c ∧ c.Closed ∧ c.Guarded ∧
    match raw[position]? with
    | some .end => c = .end
    | some (.act head target) =>
      ∃ c', cl[target]? = some c' ∧ c = .act head c'
    | some (.choice head targets) =>
      ∃ branches, c = .choice head branches ∧
        RecType.BranchCorr cl branches targets ∧ targets.length < raw.length
    | some (.alias target) =>
      ∃ c', cl[target]? = some c' ∧
        ((∃ body, c = .mu body ∧ target = position + 1 ∧ c' = c.unfold) ∨
          (c' = c ∧ target < position))
    | none => False

/-- The labelled successor positions of a branch list are one per entry. -/
private theorem RecType.length_branchTargets {A C L : Type} :
    ∀ (start : Nat) (entries : List (L × RecType A C L)),
      (RecType.branchTargets start entries).length = entries.length
  | _, [] => rfl
  | start, (_, head) :: rest => by
    simp [RecType.branchTargets, RecType.length_branchTargets _ rest]

/-- The closure of a type under a closed guarded environment is closed and guarded. -/
private theorem RecType.substEnv_closed_guarded {A C L : Type} (G : RecType A C L)
    (env : List (RecType A C L)) (entered : Nat) (he : ∀ w ∈ env, w.Closed ∧ w.Guarded)
    (hc : G.closedAt env.length = true) (hg : G.guardedAt entered = true) :
    (RecType.substEnv 0 env G).Closed ∧ (RecType.substEnv 0 env G).Guarded := by
  have hc' : G.closedAt (0 + env.length) = true := by rw [Nat.zero_add]; exact hc
  exact ⟨RecType.closedAt_substEnv G 0 env hc' fun w hw => (he w hw).1,
    RecType.guardedAt_substEnv G 0 0 env
      (RecType.guardedAt_mono G 0 entered (Nat.zero_le _) hg) hc'
      fun w hw m => RecType.guardedAt_of_closedAt w 0 (he w hw).1 (he w hw).2 m⟩

mutual
/-- Every position of a type laid out at `start` satisfies `NodeOk`, given the binder
positions and their closures. -/
private theorem RecType.nodeOk_segment {A C L : Type}
    (raw : List (RecType.Node A C L Nat)) (cl : List (RecType A C L)) :
    ∀ (G : RecType A C L) (binders : List Nat) (start entered : Nat)
      (env : List (RecType A C L)),
      binders.length = env.length →
      (∀ j (hj : j < binders.length), binders[j] < start ∧ cl[binders[j]]? = env[j]?) →
      (∀ w ∈ env, w.Closed ∧ w.Guarded) →
      G.closedAt env.length = true → G.guardedAt entered = true →
      (∀ k < G.nodeCount, raw[start + k]? = (G.rawNodes binders start)[k]? ∧
        cl[start + k]? = (RecType.closures env G)[k]?) →
      ∀ k < G.nodeCount, RecType.NodeOk raw cl (start + k)
  | .end, binders, start, entered, env, _, _, he, hc, hg, hseg => by
    intro k hk
    have hk0 : k = 0 := by simp [RecType.nodeCount] at hk; omega
    subst hk0
    obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecType.nodeCount])
    simp only [RecType.rawNodes, RecType.closures, List.getElem?_cons_zero] at hr hcl
    unfold RecType.NodeOk
    rw [hr]
    exact ⟨_, hcl, rfl, rfl, rfl⟩
  | .act head next, binders, start, entered, env, hlen, hbind, he, hc, hg,
      hseg => by
    intro k hk
    rcases k with _ | k
    · obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecType.nodeCount])
      obtain ⟨-, hcl1⟩ := hseg 1 (by
        have := next.nodeCount_pos
        simp [RecType.nodeCount]
        omega)
      simp only [RecType.rawNodes, RecType.closures, List.getElem?_cons_zero]
        at hr hcl
      simp only [RecType.closures, List.getElem?_cons_succ,
        RecType.closures_head] at hcl1
      have hcg := RecType.substEnv_closed_guarded
        (.act head next) env entered he hc hg
      unfold RecType.NodeOk
      rw [hr]
      exact ⟨_, hcl, hcg.1, hcg.2, _, hcl1, rfl⟩
    · have hk' : k < next.nodeCount := by simp [RecType.nodeCount] at hk; omega
      have := RecType.nodeOk_segment raw cl next binders (start + 1) 0 env hlen
        (fun j hj => ⟨by have := (hbind j hj).1; omega, (hbind j hj).2⟩) he hc hg
        (fun k' hk' => by
          obtain ⟨h1, h2⟩ := hseg (k' + 1) (by simp [RecType.nodeCount]; omega)
          simp only [RecType.rawNodes, RecType.closures,
            List.getElem?_cons_succ] at h1 h2
          rw [show start + 1 + k' = start + (k' + 1) by omega]
          exact ⟨h1, h2⟩) k hk'
      rwa [show start + 1 + k = start + (k + 1) by omega] at this
  | .choice head branches, binders, start, entered, env, hlen, hbind, he, hc, hg,
      hseg => by
    have hb := RecType.Branches.nodeOk_segment raw cl branches binders (start + 1) env hlen
      (fun j hj => ⟨by have := (hbind j hj).1; omega, (hbind j hj).2⟩) he hc hg
      (fun k' hk' => by
        obtain ⟨h1, h2⟩ := hseg (k' + 1) (by simp [RecType.nodeCount]; omega)
        simp only [RecType.rawNodes, RecType.closures,
          List.getElem?_cons_succ] at h1 h2
        rw [show start + 1 + k' = start + (k' + 1) by omega]
        exact ⟨h1, h2⟩)
    intro k hk
    rcases k with _ | k
    · obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecType.nodeCount])
      simp only [RecType.rawNodes, RecType.closures, List.getElem?_cons_zero]
        at hr hcl
      have hcg := RecType.substEnv_closed_guarded
        (.choice head branches) env entered he hc hg
      have hlast := (hseg branches.nodeCount (by simp [RecType.nodeCount])).1
      have hlen' : start + branches.nodeCount < raw.length := by
        by_contra hcon
        rw [List.getElem?_eq_none (by omega)] at hlast
        have : branches.nodeCount < (RecType.rawNodes binders start
            (.choice head branches)).length := by
          rw [RecType.length_rawNodes]
          simp [RecType.nodeCount]
        rw [List.getElem?_eq_getElem this] at hlast
        cases hlast
      unfold RecType.NodeOk
      rw [hr]
      refine ⟨_, hcl, hcg.1, hcg.2, _, rfl, hb.2, ?_⟩
      rw [RecType.length_branchTargets]
      have := RecType.Branches.length_entries_le branches
      omega
    · have hk' : k < branches.nodeCount := by simp [RecType.nodeCount] at hk; omega
      have := hb.1 k hk'
      rwa [show start + 1 + k = start + (k + 1) by omega] at this
  | .mu body, binders, start, entered, env, hlen, hbind, he, hc, hg, hseg => by
    obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecType.nodeCount])
    simp only [RecType.rawNodes, RecType.closures, List.getElem?_cons_zero]
      at hr hcl
    have hcg := RecType.substEnv_closed_guarded (.mu body) env entered he hc hg
    have hcg' : (RecType.mu (RecType.substEnv 1 env body)).Closed ∧
        (RecType.mu (RecType.substEnv 1 env body)).Guarded := hcg
    have he' : ∀ w ∈ (RecType.mu (RecType.substEnv 1 env body) :: env),
        w.Closed ∧ w.Guarded := by
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hcg'
      · exact he w hw
    intro k hk
    rcases k with _ | k
    · obtain ⟨-, hcl1⟩ := hseg 1 (by
        have := body.nodeCount_pos
        simp [RecType.nodeCount]
        omega)
      simp only [RecType.closures, List.getElem?_cons_succ,
        RecType.closures_head] at hcl1
      have hcomp := RecType.substAt_substEnv body 0
        (.mu (RecType.substEnv 1 env body)) env
        (by rw [Nat.zero_add, Nat.add_comm]; exact hc) hcg'.1 fun w hw => (he w hw).1
      unfold RecType.NodeOk
      rw [hr]
      exact ⟨_, hcl, hcg'.1, hcg'.2, _, hcl1,
        Or.inl ⟨_, rfl, rfl, hcomp.symm⟩⟩
    · have hk' : k < body.nodeCount := by simp [RecType.nodeCount] at hk; omega
      have := RecType.nodeOk_segment raw cl body (start :: binders) (start + 1)
        (entered + 1) (.mu (RecType.substEnv 1 env body) :: env)
        (by simp [hlen])
        (fun j hj => by
          rcases j with _ | j
          · exact ⟨by simp, by simpa using hcl⟩
          · have hj' : j < binders.length := by simpa using hj
            obtain ⟨h1, h2⟩ := hbind j hj'
            exact ⟨by simp; omega, by simpa using h2⟩)
        he' (by rw [List.length_cons]; exact hc) hg
        (fun k' hk' => by
          obtain ⟨h1, h2⟩ := hseg (k' + 1) (by simp [RecType.nodeCount]; omega)
          simp only [RecType.rawNodes, RecType.closures,
            List.getElem?_cons_succ] at h1 h2
          rw [show start + 1 + k' = start + (k' + 1) by omega]
          exact ⟨h1, h2⟩) k hk'
      rwa [show start + 1 + k = start + (k + 1) by omega] at this
  | .var index, binders, start, entered, env, hlen, hbind, he, hc, _, hseg => by
    intro k hk
    have hk0 : k = 0 := by simp [RecType.nodeCount] at hk; omega
    subst hk0
    obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecType.nodeCount])
    simp only [RecType.rawNodes, RecType.closures, List.getElem?_cons_zero] at hr hcl
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    have hi : index < binders.length := by omega
    obtain ⟨hlt, hbc⟩ := hbind index hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at hcl
    rw [List.getElem?_eq_getElem hc] at hbc
    unfold RecType.NodeOk
    rw [hr]
    exact ⟨_, hcl, (he _ (List.getElem_mem hc)).1, (he _ (List.getElem_mem hc)).2, _, hbc,
      Or.inr ⟨rfl, hlt⟩⟩

/-- Every position of a branch list laid out at `start` satisfies `NodeOk`, and the closures of
its entries correspond to their start positions. -/
private theorem RecType.Branches.nodeOk_segment {A C L : Type}
    (raw : List (RecType.Node A C L Nat)) (cl : List (RecType A C L)) :
    ∀ (branches : RecType.Branches A C L) (binders : List Nat) (start : Nat)
      (env : List (RecType A C L)),
      binders.length = env.length →
      (∀ j (hj : j < binders.length), binders[j] < start ∧ cl[binders[j]]? = env[j]?) →
      (∀ w ∈ env, w.Closed ∧ w.Guarded) →
      branches.closedAt env.length = true → branches.guardedAt = true →
      (∀ k < branches.nodeCount, raw[start + k]? = (branches.rawNodes binders start)[k]? ∧
        cl[start + k]? = (RecType.Branches.closures env branches)[k]?) →
      (∀ k < branches.nodeCount, RecType.NodeOk raw cl (start + k)) ∧
        RecType.BranchCorr cl (RecType.Branches.substEnv 0 env branches)
          (RecType.branchTargets start branches.entries)
  | .nil, _, _, _, _, _, _, _, _, _ => ⟨fun k hk => by
      simp [RecType.Branches.nodeCount] at hk, trivial⟩
  | .cons label head tail, binders, start, env, hlen, hbind, he, hc, hg, hseg => by
    simp only [RecType.Branches.closedAt, RecType.Branches.guardedAt,
      Bool.and_eq_true] at hc hg
    have hpos := head.nodeCount_pos
    have hhead := RecType.nodeOk_segment raw cl head binders start 0 env hlen hbind he
      hc.1 hg.1 (fun k hk => by
        obtain ⟨h1, h2⟩ := hseg k (by simp [RecType.Branches.nodeCount]; omega)
        simp only [RecType.Branches.rawNodes, RecType.Branches.closures] at h1 h2
        rw [List.getElem?_append_left (by rw [RecType.length_rawNodes]; exact hk)] at h1
        rw [List.getElem?_append_left (by rw [RecType.length_closures]; exact hk)] at h2
        exact ⟨h1, h2⟩)
    have htail := RecType.Branches.nodeOk_segment raw cl tail binders
      (start + head.nodeCount) env hlen
      (fun j hj => ⟨by have := (hbind j hj).1; omega, (hbind j hj).2⟩) he hc.2 hg.2
      (fun k hk => by
        obtain ⟨h1, h2⟩ := hseg (head.nodeCount + k)
          (by simp [RecType.Branches.nodeCount]; omega)
        simp only [RecType.Branches.rawNodes, RecType.Branches.closures] at h1 h2
        rw [List.getElem?_append_right (by rw [RecType.length_rawNodes]; omega),
          RecType.length_rawNodes] at h1
        rw [List.getElem?_append_right (by rw [RecType.length_closures]; omega),
          RecType.length_closures] at h2
        rw [show start + head.nodeCount + k = start + (head.nodeCount + k) by omega]
        simpa using And.intro h1 h2)
    refine ⟨fun k hk => ?_, ?_⟩
    · by_cases hk' : k < head.nodeCount
      · exact hhead k hk'
      · have := htail.1 (k - head.nodeCount) (by
          simp [RecType.Branches.nodeCount] at hk
          omega)
        rwa [show start + head.nodeCount + (k - head.nodeCount) = start + k by omega] at this
    · obtain ⟨-, h2⟩ := hseg 0 (by simp [RecType.Branches.nodeCount]; omega)
      simp only [RecType.Branches.closures, Nat.add_zero] at h2
      rw [List.getElem?_append_left (by rw [RecType.length_closures]; exact hpos),
        RecType.closures_head] at h2
      exact ⟨rfl, h2, htail.2⟩
end

/-- A type with no leading binder is its own head normal form. -/
private theorem RecType.hnf_of_leadingMus_eq_zero {A C L : Type} {G : RecType A C L}
    (h : G.leadingMus = 0) : G.hnf = G := by
  unfold RecType.hnf
  rw [h]
  rfl

/-- Unfolding a binder whose chain ends in a head keeps the head normal form. -/
private theorem RecType.hnf_unfold_of_headOk {A C L : Type} (body : RecType A C L)
    (h : (RecType.mu body).HeadOk) :
    (RecType.mu body).unfold.hnf = (RecType.mu body).hnf := by
  obtain ⟨-, h2⟩ := RecType.headOk_substAt body 0 (.mu body) h
  have h2' : (RecType.mu body).unfold.leadingMus = body.leadingMus := h2
  unfold RecType.hnf
  rw [h2']
  exact (Function.iterate_succ_apply _ _ _).symm

/-- The closure list entries match their labelled successors (`lookup` direction). -/
private theorem RecType.BranchCorr.lookup {A C L : Type} [DecidableEq L]
    {cl : List (RecType A C L)} :
    ∀ (branches : RecType.Branches A C L) (targets : List (L × Nat)) (label : L)
      (next : RecType A C L), RecType.BranchCorr cl branches targets →
      branches.lookup label = some next →
        ∃ target, List.lookup label targets = some target ∧ cl[target]? = some next
  | .nil, _, _, _, _, h => by simp [RecType.Branches.lookup] at h
  | .cons _ _ _, [], _, _, hb, _ => hb.elim
  | .cons entryLabel head tail, (label', target) :: rest, label, next, hb, h => by
    obtain ⟨rfl, h1, h2⟩ := hb
    by_cases hl : label = entryLabel
    · simp only [RecType.Branches.lookup, hl, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨target, by simp [hl], h1⟩
    · simp only [RecType.Branches.lookup, hl, ↓reduceIte] at h
      obtain ⟨t, ht1, ht2⟩ := RecType.BranchCorr.lookup tail rest label next h2 h
      exact ⟨t, by simp [lookup_cons_ite', hl, ht1], ht2⟩

/-- The closure list entries match their labelled successors (`List.lookup` direction). -/
private theorem RecType.BranchCorr.listLookup {A C L : Type} [DecidableEq L]
    {cl : List (RecType A C L)} :
    ∀ (branches : RecType.Branches A C L) (targets : List (L × Nat)) (label : L)
      (target : Nat), RecType.BranchCorr cl branches targets →
      List.lookup label targets = some target →
        ∃ next, branches.lookup label = some next ∧ cl[target]? = some next
  | _, [], _, _, _, h => by simp at h
  | .nil, _ :: _, _, _, hb, _ => hb.elim
  | .cons entryLabel head tail, (label', target') :: rest, label, target, hb, h => by
    obtain ⟨rfl, h1, h2⟩ := hb
    by_cases hl : label = entryLabel
    · simp only [lookup_cons_ite', hl, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨head, by simp [RecType.Branches.lookup, hl], h1⟩
    · simp only [lookup_cons_ite', hl, ↓reduceIte] at h
      obtain ⟨x, hx1, hx2⟩ := RecType.BranchCorr.listLookup tail rest label target h2 h
      exact ⟨x, by simp [RecType.Branches.lookup, hl, hx1], hx2⟩

/-- `List.lookup` commutes with renaming the successors. -/
private theorem lookup_map' {L α β : Type} [DecidableEq L] (f : α → β) (label : L) :
    ∀ (entries : List (L × α)),
      List.lookup label (entries.map fun entry => (entry.1, f entry.2)) =
        (List.lookup label entries).map f
  | [] => rfl
  | (entryLabel, value) :: rest => by
    by_cases hl : label = entryLabel
    · simp [hl]
    · simp [lookup_cons_ite', hl, lookup_map' f label rest]

/-- Every position of the binding graph of a closed guarded type satisfies `NodeOk`. -/
private theorem RecType.nodeOk_resolve {A C L : Type} {G : RecType A C L}
    (hc : G.Closed) (hg : G.Guarded) :
    ∀ position < G.nodeCount,
      RecType.NodeOk (G.rawNodes [] 0) (RecType.closures [] G) position := by
  intro position hp
  have := RecType.nodeOk_segment (G.rawNodes [] 0) (RecType.closures [] G) G [] 0 0
    [] rfl (fun j hj => by simp at hj) (fun w hw => by simp at hw) hc hg
    (fun k _ => by simp) position hp
  simpa using this

/-- The root closure of a closed type is the type. -/
private theorem RecType.closures_root {A C L : Type} {G : RecType A C L}
    (hc : G.Closed) : (RecType.closures [] G)[0]? = some G := by
  rw [RecType.closures_head, RecType.substEnv_nil G 0 hc]

/-- Measure for alias following: leading binders of the closure first, then the position. -/
private def RecType.aliasMeasure {A C L : Type} (G : RecType A C L)
    (position : Nat) : Nat :=
  ((RecType.closures [] G)[position]?.getD .end).leadingMus * G.nodeCount + position

/-- Following aliases from any node of the binding graph of a closed guarded type reaches a
non-alias node whose closure is the head normal form of the node's closure. -/
private theorem RecType.follow_resolve {A C L : Type} {G : RecType A C L}
    (hc : G.Closed) (hg : G.Guarded) :
    ∀ (fuel : Nat) (position : Fin G.resolve.size),
      (Finset.univ.filter (fun other : Fin G.resolve.size =>
        G.aliasMeasure other.val < G.aliasMeasure position.val)).card < fuel →
      ∃ (target : Nat) (node : RecType.Node A C L Nat) (c c' : RecType A C L),
        (G.rawNodes [] 0)[target]? = some node ∧ (∀ t, node ≠ .alias t) ∧
        G.resolve.follow fuel position =
          some (node.map fun index => ⟨index % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩) ∧
        (RecType.closures [] G)[position.val]? = some c ∧
        (RecType.closures [] G)[target]? = some c' ∧ c.hnf = c' ∧
        RecType.NodeOk (G.rawNodes [] 0) (RecType.closures [] G) target
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, position, h => by
    have hok := RecType.nodeOk_resolve hc hg position.val position.isLt
    have hok' := hok
    obtain ⟨c, hcl, hcc, hcg, hmatch⟩ := hok
    have hnode : G.resolve.node position = (((G.rawNodes [] 0)[position.val]?).getD .end).map
        fun index => ⟨index % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩ := rfl
    have hlen : (RecType.closures [] G).length = G.nodeCount :=
      RecType.length_closures [] G
    generalize hraw : (G.rawNodes [] 0)[position.val]? = rawNode at hmatch hnode
    rcases rawNode with _ | node
    · exact hmatch.elim
    cases hnodeAlias : node with
    | «alias» target =>
      rw [hnodeAlias] at hmatch hnode
      obtain ⟨c', hcl', hstep⟩ := hmatch
      have htarget : target < G.nodeCount := by
        rw [← hlen]
        exact (List.getElem?_eq_some_iff.1 hcl').1
      have hfin : (⟨target % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩ : Fin G.nodeCount) =
          ⟨target, htarget⟩ := Fin.ext (Nat.mod_eq_of_lt htarget)
      have hmeasure : (c'.leadingMus * G.nodeCount + target) <
          (c.leadingMus * G.nodeCount + position.val) := by
        rcases hstep with ⟨body, rfl, rfl, rfl⟩ | ⟨rfl, hlt⟩
        · have hhead := RecType.headOk_of_closedAt (.mu body) 0 hcc hcg
          obtain ⟨-, h2⟩ := RecType.headOk_substAt body 0 (.mu body) hhead
          have h2' : (RecType.mu body).unfold.leadingMus = body.leadingMus := h2
          rw [h2']
          simp only [RecType.leadingMus, Nat.add_mul, Nat.one_mul]
          omega
        · omega
      have hm1 : G.aliasMeasure target = c'.leadingMus * G.nodeCount + target := by
        simp [RecType.aliasMeasure, hcl']
      have hm2 : G.aliasMeasure position.val = c.leadingMus * G.nodeCount + position.val := by
        simp [RecType.aliasMeasure, hcl]
      have hcard := Finset.card_lt_card (s := Finset.univ.filter (fun other : Fin G.resolve.size =>
          G.aliasMeasure other.val < G.aliasMeasure target))
        (t := Finset.univ.filter (fun other : Fin G.resolve.size =>
          G.aliasMeasure other.val < G.aliasMeasure position.val)) (by
          refine ⟨fun x hx => ?_, fun hsub => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            omega
          · have hmem : (⟨target, htarget⟩ : Fin G.resolve.size) ∈
                Finset.univ.filter (fun other : Fin G.resolve.size =>
                  G.aliasMeasure other.val < G.aliasMeasure position.val) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            have := hsub hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            omega)
      obtain ⟨t', node', d, d', h1, h2, h3, h4, h5, h6, h7⟩ :=
        RecType.follow_resolve hc hg fuel ⟨target, htarget⟩
          (lt_of_lt_of_le hcard (Nat.lt_succ_iff.mp h))
      rw [hcl'] at h4
      cases h4
      refine ⟨t', node', c, d', h1, h2, ?_, hcl, h5, ?_, h7⟩
      · simp only [RecType.Graph.follow]
        rw [hnode]
        simp only [Option.getD_some, RecType.Node.map]
        convert h3 using 2
        · exact Fin.ext (Nat.mod_eq_of_lt htarget)
        · rfl
      · rcases hstep with ⟨body, rfl, rfl, rfl⟩ | ⟨rfl, _⟩
        · rw [← RecType.hnf_unfold_of_headOk body
            (RecType.headOk_of_closedAt (.mu body) 0 hcc hcg)]
          exact h6
        · exact h6
    | _ =>
      have hzero : c.leadingMus = 0 := by
        rw [hnodeAlias] at hmatch
        first
          | (rw [hmatch]; rfl)
          | (obtain ⟨_, _, rfl⟩ := hmatch; rfl)
          | (obtain ⟨_, rfl, _⟩ := hmatch; rfl)
      refine ⟨position.val, _, c, c, hraw, fun t ht => by simp [hnodeAlias] at ht, ?_, hcl,
        hcl, RecType.hnf_of_leadingMus_eq_zero hzero, ?_⟩
      · simp only [RecType.Graph.follow]
        rw [hnode]
        simp [RecType.Node.map, hnodeAlias]
      · exact hok'

/-- A closure position is a node position. -/
private theorem RecType.lt_of_closures {A C L : Type} {G : RecType A C L}
    {position : Nat} {c : RecType A C L}
    (h : (RecType.closures [] G)[position]? = some c) : position < G.nodeCount := by
  rw [← RecType.length_closures [] G]
  exact (List.getElem?_eq_some_iff.1 h).1

/-- The head of any node of the binding graph of a closed guarded type: a non-alias raw node
whose closure is the head normal form of the node's closure. -/
private theorem RecType.head_resolve {A C L : Type} {G : RecType A C L}
    (hc : G.Closed) (hg : G.Guarded) (position : Fin G.resolve.size) :
    ∃ (target : Nat) (node : RecType.Node A C L Nat) (c c' : RecType A C L),
      (G.rawNodes [] 0)[target]? = some node ∧ (∀ t, node ≠ .alias t) ∧
      G.resolve.head position =
        some (node.map fun index => ⟨index % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩) ∧
      (RecType.closures [] G)[position.val]? = some c ∧
      (RecType.closures [] G)[target]? = some c' ∧ c.hnf = c' ∧
      RecType.NodeOk (G.rawNodes [] 0) (RecType.closures [] G) target := by
  apply RecType.follow_resolve hc hg
  refine lt_of_lt_of_le (Finset.card_lt_card ?_) (le_of_eq (Finset.card_univ.trans ?_))
  · exact Finset.filter_ssubset.2 ⟨position, Finset.mem_univ _, lt_irrefl _⟩
  · exact Fintype.card_fin _

/-- Adequacy of binding graphs: a closed guarded type is bisimilar to the root of its graph. -/
theorem RecType.resolve_adequate {A C L : Type} [DecidableEq L] {G : RecType A C L}
    (hc : G.Closed) (hg : G.Guarded) :
    _root_.Cslib.LTS.Bisimilarity RecType.obsLTS G.resolve.obsLTS G G.resolve.root := by
  refine ⟨fun t position => (RecType.closures [] G)[position.val]? = some t,
    RecType.closures_root hc, ?_⟩
  intro t position ht obs
  obtain ⟨target, node, c, c', hraw, hna, hhead, hcl, hcl', hhnf, hok⟩ :=
    RecType.head_resolve hc hg position
  rw [ht] at hcl
  cases hcl
  obtain ⟨d, hd, -, -, hmatch⟩ := hok
  rw [hcl'] at hd
  cases hd
  rw [hraw] at hmatch
  constructor
  · intro t₁ htr
    cases htr with
    | done h1 =>
      rw [hhnf] at h1
      subst h1
      cases node with
      | «end» => exact ⟨position, .done (by rw [hhead]; rfl), ht⟩
      | act hd x =>
        obtain ⟨_, _, h⟩ := hmatch
        cases h
      | choice ch ts =>
        obtain ⟨_, h, _⟩ := hmatch
        cases h
      | «alias» x => exact absurd rfl (hna x)
    | act h1 =>
      rw [hhnf] at h1
      subst h1
      cases node with
      | «end» => cases hmatch
      | act hd x =>
        obtain ⟨c₂, hc₂, h⟩ := hmatch
        simp only [RecType.act.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, .act (by rw [hhead]; rfl),
          by simpa [Nat.mod_eq_of_lt (RecType.lt_of_closures hc₂)] using hc₂⟩
      | choice ch ts =>
        obtain ⟨_, h, _⟩ := hmatch
        cases h
      | «alias» x => exact absurd rfl (hna x)
    | choiceHead h1 =>
      rw [hhnf] at h1
      subst h1
      cases node with
      | «end» => cases hmatch
      | act hd x =>
        obtain ⟨_, _, h⟩ := hmatch
        cases h
      | choice ch ts =>
        obtain ⟨_, h, _⟩ := hmatch
        simp only [RecType.choice.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨position, .choiceHead (by rw [hhead]; rfl), ht⟩
      | «alias» x => exact absurd rfl (hna x)
    | choice h1 hl =>
      rw [hhnf] at h1
      subst h1
      cases node with
      | «end» => cases hmatch
      | act hd x =>
        obtain ⟨_, _, h⟩ := hmatch
        cases h
      | choice ch ts =>
        obtain ⟨_, h, hcorr, -⟩ := hmatch
        simp only [RecType.choice.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨x, hx1, hx2⟩ := RecType.BranchCorr.lookup _ ts _ _ hcorr hl
        refine ⟨⟨x % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩,
          .choice (by rw [hhead]; rfl) ?_, ?_⟩
        · exact (lookup_map' (fun index : Nat =>
            (⟨index % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩ : Fin G.resolve.size)) _ ts).trans
            (by rw [hx1]; rfl)
        · simpa [Nat.mod_eq_of_lt (RecType.lt_of_closures hx2)] using hx2
      | «alias» x => exact absurd rfl (hna x)
  · intro q₁ htr
    cases htr with
    | done h1 =>
      rw [hhead] at h1
      cases node with
      | «end» =>
        have : c' = .end := hmatch
        exact ⟨t, .done (hhnf.trans this), ht⟩
      | act hd x => cases h1
      | choice ch ts => cases h1
      | «alias» x => cases h1
    | act h1 =>
      rw [hhead] at h1
      cases node with
      | «end» => cases h1
      | act hd x =>
        simp only [RecType.Node.map, Option.some.injEq, RecType.Node.act.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨c₂, hc₂, h⟩ := hmatch
        exact ⟨c₂, .act (hhnf.trans h),
          by simpa [Nat.mod_eq_of_lt (RecType.lt_of_closures hc₂)] using hc₂⟩
      | choice ch ts => cases h1
      | «alias» x => cases h1
    | choiceHead h1 =>
      rw [hhead] at h1
      cases node with
      | «end» => cases h1
      | act hd x => cases h1
      | choice ch ts =>
        simp only [RecType.Node.map, Option.some.injEq,
          RecType.Node.choice.injEq] at h1
        obtain ⟨rfl, -⟩ := h1
        obtain ⟨bs, h, -, -⟩ := hmatch
        exact ⟨t, .choiceHead (hhnf.trans h), ht⟩
      | «alias» x => cases h1
    | choice h1 hl =>
      rw [hhead] at h1
      cases node with
      | «end» => cases h1
      | act hd x => cases h1
      | choice ch ts =>
        simp only [RecType.Node.map, Option.some.injEq,
          RecType.Node.choice.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨bs, h, hcorr, -⟩ := hmatch
        have hl' := (lookup_map' (fun index : Nat =>
          (⟨index % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩ : Fin G.resolve.size)) _
          ts).symm.trans hl
        obtain ⟨x, hx1, hx2⟩ := Option.map_eq_some_iff.1 hl'
        obtain ⟨y, hy1, hy2⟩ := RecType.BranchCorr.listLookup bs ts _ x hcorr hx1
        subst hx2
        exact ⟨y, .choice (hhnf.trans h) hy1,
          by simpa [Nat.mod_eq_of_lt (RecType.lt_of_closures hy2)] using hy2⟩
      | «alias» x => cases h1

/-- Head check of a pair of nodes: `none` when the observations at the two heads differ,
else the successor pairs still to check: the continuations of a common action, or the
labelled continuation pairs of a common choice (label sets compared as sets, one first-match
pair per branch entry of the first node). Completion and the head observation of a choice are
self-loops covered by the current pair and give no pair (`some []`), as do two nodes without
a head. -/
def RecType.Graph.pairCheck {A C L : Type} [DecidableEq A] [DecidableEq C]
    [DecidableEq L] (graph graph' : RecType.Graph A C L) (position : Fin graph.size)
    (position' : Fin graph'.size) : Option (List (Fin graph.size × Fin graph'.size)) :=
  match graph.head position, graph'.head position' with
  | none, none => some []
  | some .end, some .end => some []
  | some (.act head next), some (.act head' next') =>
    if head = head' then some [(next, next')]
    else none
  | some (.choice head branches), some (.choice head' branches') =>
    if head = head' ∧ RecType.Graph.sameLabels branches branches' = true then
      some (RecType.Graph.labelPairs branches branches')
    else none
  | _, _ => none

/-- Explore the pairs of nodes reachable from a worklist by common observations, checking
each pair once; `false` on a head mismatch, or if `fuel` runs out before the worklist does.
Pairs already in `seen` are trusted and skipped without a check. Every step, a skip included,
uses one unit of fuel, and returning `true` at the empty worklist needs one more unit, so an
empty worklist with fuel `0` gives `false`. `treeEqB` starts with no pair in `seen`. -/
def RecType.Graph.explore {A C L : Type} [DecidableEq A] [DecidableEq C]
    [DecidableEq L] (graph graph' : RecType.Graph A C L) :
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

/-- Decision procedure for `TreeEq` on closed guarded recursive types
(`treeEqB_iff`); it checks neither closedness, guardedness nor label validity. It explores
the pairs of graph nodes reachable from the two roots, starting with no pair marked checked.
The exploration bound is derived from the two graph sizes: each pair is checked once.
Matching actions push one continuation pair; matching choices push one pair per branch
entry of the first resolved choice head; matched completions push none. -/
def RecType.treeEqB {A C L : Type} [DecidableEq A] [DecidableEq C] [DecidableEq L]
    (G G' : RecType A C L) : Bool :=
  let graph := G.resolve
  let graph' := G'.resolve
  graph.explore graph' (1 + graph.size * graph'.size * (graph.size + graph'.size + 1))
    [(graph.root, graph'.root)] []

/-- A found label belongs to an entry. -/
theorem lookup_mem' {L α : Type} [DecidableEq L] (label : L) :
    ∀ (entries : List (L × α)) (value : α), List.lookup label entries = some value →
      (label, value) ∈ entries := by
  intro entries value h
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp

/-- The label of every entry is found. -/
private theorem lookup_isSome_of_mem' {L α : Type} [DecidableEq L] :
    ∀ (entries : List (L × α)) (entry : L × α), entry ∈ entries →
      (List.lookup entry.1 entries).isSome = true :=
  fun _ entry h => List.lookup_isSome_iff.2 ⟨entry, h, by simp⟩

/-- Members of `RecType.Graph.labelPairs` are successors found under one label. -/
theorem mem_labelPairs {L α β : Type} [DecidableEq L] {entries : List (L × α)}
    {entries' : List (L × β)} {pair : α × β}
    (h : pair ∈ RecType.Graph.labelPairs entries entries') :
    ∃ label, List.lookup label entries = some pair.1 ∧
      List.lookup label entries' = some pair.2 := by
  unfold RecType.Graph.labelPairs at h
  obtain ⟨entry, -, he⟩ := List.mem_filterMap.1 h
  revert he
  cases h1 : List.lookup entry.1 entries <;> cases h2 : List.lookup entry.1 entries' <;>
    simp only [reduceCtorEq, Option.some.injEq, false_implies]
  intro he
  subst he
  exact ⟨entry.1, h1, h2⟩

/-- Successors found under one label are in `RecType.Graph.labelPairs`. -/
theorem labelPairs_mem {L α β : Type} [DecidableEq L] {entries : List (L × α)}
    {entries' : List (L × β)} {label : L} {a : α} {b : β}
    (ha : List.lookup label entries = some a) (hb : List.lookup label entries' = some b) :
    (a, b) ∈ RecType.Graph.labelPairs entries entries' := by
  unfold RecType.Graph.labelPairs
  refine List.mem_filterMap.2 ⟨(label, a), lookup_mem' label entries a ha, ?_⟩
  simp [ha, hb]

/-- `RecType.Graph.labelPairs` has at most one pair per entry of its first argument. -/
private theorem length_labelPairs_le {L α β : Type} [DecidableEq L] (entries : List (L × α))
    (entries' : List (L × β)) :
    (RecType.Graph.labelPairs entries entries').length ≤ entries.length :=
  List.length_filterMap_le _ _

/-- `RecType.Graph.sameLabels` compares the two label sets. -/
private theorem sameLabels_iff {L α β : Type} [DecidableEq L] (entries : List (L × α))
    (entries' : List (L × β)) :
    RecType.Graph.sameLabels entries entries' = true ↔
      (∀ entry ∈ entries, (List.lookup entry.1 entries').isSome = true) ∧
        ∀ entry ∈ entries', (List.lookup entry.1 entries).isSome = true := by
  simp [RecType.Graph.sameLabels, List.all_eq_true]

/-- Following aliases never stops at an alias. -/
private theorem RecType.Graph.follow_ne_alias {A C L : Type}
    (graph : RecType.Graph A C L) :
    ∀ (fuel : Nat) (position target : Fin graph.size),
      graph.follow fuel position ≠ some (.alias target)
  | 0, _, _ => by simp [RecType.Graph.follow]
  | fuel + 1, position, target => by
    simp only [RecType.Graph.follow]
    cases h : graph.node position with
    | «alias» next => exact RecType.Graph.follow_ne_alias graph fuel next target
    | _ => simp

/-- The possible results of a successful head check. -/
private theorem RecType.Graph.pairCheck_eq_some {A C L : Type} [DecidableEq A]
    [DecidableEq C] [DecidableEq L] {graph graph' : RecType.Graph A C L}
    {position : Fin graph.size} {position' : Fin graph'.size}
    {next : List (Fin graph.size × Fin graph'.size)}
    (h : graph.pairCheck graph' position position' = some next) :
    (graph.head position = none ∧ graph'.head position' = none ∧ next = []) ∨
    (graph.head position = some .end ∧ graph'.head position' = some .end ∧ next = []) ∨
    (∃ head a b, graph.head position = some (.act head a) ∧
      graph'.head position' = some (.act head b) ∧ next = [(a, b)]) ∨
    (∃ head targets targets',
      graph.head position = some (.choice head targets) ∧
      graph'.head position' = some (.choice head targets') ∧
      RecType.Graph.sameLabels targets targets' = true ∧
        next = RecType.Graph.labelPairs targets targets') := by
  unfold RecType.Graph.pairCheck at h
  cases h1 : graph.head position with
  | none =>
    cases h2 : graph'.head position' with
    | none =>
      rw [h1, h2] at h
      exact Or.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩
    | some node' =>
      rw [h1, h2] at h
      cases node' <;> simp at h
  | some node =>
    cases h2 : graph'.head position' with
    | none =>
      rw [h1, h2] at h
      cases node <;> simp at h
    | some node' =>
      rw [h1, h2] at h
      cases node <;> cases node' <;> simp only [reduceCtorEq] at h
      · exact Or.inr (Or.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩)
      · split at h
        · rename_i hc
          obtain rfl := hc
          exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, (Option.some.inj h).symm⟩))
        · cases h
      · split at h
        · rename_i hc
          obtain ⟨rfl, hl⟩ := hc
          exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, hl, (Option.some.inj h).symm⟩))
        · cases h

/-- A successful head check answers every observation of the first node. -/
private theorem RecType.Graph.pairCheck_forward {A C L : Type} [DecidableEq A]
    [DecidableEq C] [DecidableEq L] {graph graph' : RecType.Graph A C L}
    {position : Fin graph.size} {position' : Fin graph'.size}
    {next : List (Fin graph.size × Fin graph'.size)}
    (h : graph.pairCheck graph' position position' = some next) :
    ∀ obs a, graph.Edge position obs a → ∃ b, graph'.Edge position' obs b ∧
      ((a, b) ∈ next ∨ (a = position ∧ b = position')) := by
  intro obs a htr
  rcases RecType.Graph.pairCheck_eq_some h with
    ⟨h1, -, -⟩ | ⟨h1, h2, -⟩ | ⟨hd, x, y, h1, h2, rfl⟩ | ⟨ch, ts, ts', h1, h2, hl, rfl⟩
  · cases htr <;> simp_all
  · cases htr with
    | done _ => exact ⟨_, .done h2, Or.inr ⟨rfl, rfl⟩⟩
    | act h3 => rw [h1] at h3; cases h3
    | choiceHead h3 => rw [h1] at h3; cases h3
    | choice h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | act h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecType.Node.act.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨_, .act h2, Or.inl (List.mem_singleton.2 rfl)⟩
    | choiceHead h3 => rw [h1] at h3; cases h3
    | choice h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | act h3 => rw [h1] at h3; cases h3
    | choiceHead h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecType.Node.choice.injEq] at h3
      obtain ⟨rfl, -⟩ := h3
      exact ⟨_, .choiceHead h2, Or.inr ⟨rfl, rfl⟩⟩
    | choice h3 h4 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecType.Node.choice.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
        (((sameLabels_iff _ ts').1 hl).1 _ (lookup_mem' _ _ _ h4))
      exact ⟨b, .choice h2 hb, Or.inl (labelPairs_mem h4 hb)⟩

/-- A successful head check answers every observation of the second node. -/
private theorem RecType.Graph.pairCheck_backward {A C L : Type} [DecidableEq A]
    [DecidableEq C] [DecidableEq L] {graph graph' : RecType.Graph A C L}
    {position : Fin graph.size} {position' : Fin graph'.size}
    {next : List (Fin graph.size × Fin graph'.size)}
    (h : graph.pairCheck graph' position position' = some next) :
    ∀ obs b, graph'.Edge position' obs b → ∃ a, graph.Edge position obs a ∧
      ((a, b) ∈ next ∨ (a = position ∧ b = position')) := by
  intro obs b htr
  rcases RecType.Graph.pairCheck_eq_some h with
    ⟨-, h1, -⟩ | ⟨h2, h1, -⟩ | ⟨hd, x, y, h2, h1, rfl⟩ | ⟨ch, ts, ts', h2, h1, hl, rfl⟩
  · cases htr <;> simp_all
  · cases htr with
    | done _ => exact ⟨_, .done h2, Or.inr ⟨rfl, rfl⟩⟩
    | act h3 => rw [h1] at h3; cases h3
    | choiceHead h3 => rw [h1] at h3; cases h3
    | choice h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | act h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecType.Node.act.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨_, .act h2, Or.inl (List.mem_singleton.2 rfl)⟩
    | choiceHead h3 => rw [h1] at h3; cases h3
    | choice h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | act h3 => rw [h1] at h3; cases h3
    | choiceHead h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecType.Node.choice.injEq] at h3
      obtain ⟨rfl, -⟩ := h3
      exact ⟨_, .choiceHead h2, Or.inr ⟨rfl, rfl⟩⟩
    | choice h3 h4 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecType.Node.choice.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
        (((sameLabels_iff ts _).1 hl).2 _ (lookup_mem' _ _ _ h4))
      exact ⟨a, .choice h2 ha, Or.inl (labelPairs_mem ha h4)⟩

/-- Inversion of a completion edge of a binding graph. -/
private theorem RecType.Graph.edge_done_inv {A C L : Type} [DecidableEq L]
    {graph : RecType.Graph A C L} {position next : Fin graph.size}
    (h : graph.Edge position .done next) : graph.head position = some .end ∧ next = position := by
  cases h with
  | done h => exact ⟨h, rfl⟩

/-- Inversion of an action edge of a binding graph. -/
private theorem RecType.Graph.edge_msg_inv {A C L : Type} [DecidableEq L]
    {graph : RecType.Graph A C L} {position next : Fin graph.size} {head : A}
    (h : graph.Edge position (.act head) next) :
    graph.head position = some (.act head next) := by
  cases h with
  | act h => exact h

/-- Inversion of a choice-head edge of a binding graph. -/
private theorem RecType.Graph.edge_choiceHead_inv {A C L : Type} [DecidableEq L]
    {graph : RecType.Graph A C L} {position next : Fin graph.size} {head : C}
    (h : graph.Edge position (.choiceHead head) next) :
    ∃ targets, graph.head position = some (.choice head targets) ∧ next = position := by
  cases h with
  | choiceHead h => exact ⟨_, h, rfl⟩

/-- Inversion of a labelled choice edge of a binding graph. -/
private theorem RecType.Graph.edge_choice_inv {A C L : Type} [DecidableEq L]
    {graph : RecType.Graph A C L} {position next : Fin graph.size} {head : C}
    {label : L} (h : graph.Edge position (.choice head label) next) :
    ∃ targets, graph.head position = some (.choice head targets) ∧
      List.lookup label targets = some next := by
  cases h with
  | choice h1 h2 => exact ⟨_, h1, h2⟩

/-- Bisimilar nodes of two binding graphs pass the head check, with bisimilar successor
pairs. -/
private theorem RecType.Graph.pairCheck_of_bisimilar {A C L : Type} [DecidableEq A]
    [DecidableEq C] [DecidableEq L] {graph graph' : RecType.Graph A C L}
    {position : Fin graph.size} {position' : Fin graph'.size}
    (h : _root_.Cslib.LTS.Bisimilarity graph.obsLTS graph'.obsLTS position position') :
    ∃ next, graph.pairCheck graph' position position' = some next ∧
      ∀ pair ∈ next, _root_.Cslib.LTS.Bisimilarity graph.obsLTS graph'.obsLTS pair.1 pair.2 := by
  unfold RecType.Graph.pairCheck
  cases h1 : graph.head position with
  | none =>
    cases h2 : graph'.head position' with
    | none => exact ⟨[], rfl, by simp⟩
    | some node' =>
      exfalso
      cases node' with
      | «end» =>
        obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
          (RecType.Graph.Edge.done (graph := graph') h2)
        cases htr
        simp_all
      | act hd x =>
        obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
          (RecType.Graph.Edge.act (graph := graph') h2)
        cases htr
        simp_all
      | choice ch ts =>
        obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
          (RecType.Graph.Edge.choiceHead (graph := graph') h2)
        cases htr
        simp_all
      | «alias» x => exact RecType.Graph.follow_ne_alias graph' _ _ x h2
  | some node =>
    cases node with
    | «end» =>
      obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecType.Graph.Edge.done (graph := graph) h1)
      obtain ⟨h2, -⟩ := RecType.Graph.edge_done_inv htr
      rw [h2]
      exact ⟨[], rfl, by simp⟩
    | act hd x =>
      obtain ⟨y, htr, hxy⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecType.Graph.Edge.act (graph := graph) h1)
      rw [RecType.Graph.edge_msg_inv htr]
      exact ⟨[(x, y)], by simp, by simpa using hxy⟩
    | choice ch ts =>
      obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecType.Graph.Edge.choiceHead (graph := graph) h1)
      obtain ⟨ts', h2, -⟩ := RecType.Graph.edge_choiceHead_inv htr
      rw [h2]
      have hsame : RecType.Graph.sameLabels ts ts' = true := by
        refine (sameLabels_iff ts ts').2 ⟨fun entry he => ?_, fun entry he => ?_⟩
        · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (lookup_isSome_of_mem' ts entry he)
          obtain ⟨_, htr', _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
            (RecType.Graph.Edge.choice (graph := graph) h1 ha)
          obtain ⟨ts'', h3, h4⟩ := RecType.Graph.edge_choice_inv htr'
          rw [h2] at h3
          simp only [Option.some.injEq, RecType.Node.choice.injEq, true_and] at h3
          subst h3
          rw [h4]
          rfl
        · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (lookup_isSome_of_mem' ts' entry he)
          obtain ⟨_, htr', _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
            (RecType.Graph.Edge.choice (graph := graph') h2 hb)
          obtain ⟨ts'', h3, h4⟩ := RecType.Graph.edge_choice_inv htr'
          rw [h1] at h3
          simp only [Option.some.injEq, RecType.Node.choice.injEq, true_and] at h3
          subst h3
          rw [h4]
          rfl
      refine ⟨RecType.Graph.labelPairs ts ts', by simp [hsame], fun pair hp => ?_⟩
      obtain ⟨label, ha, hb⟩ := mem_labelPairs hp
      obtain ⟨y, htr', hxy⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecType.Graph.Edge.choice (graph := graph) h1 ha)
      obtain ⟨ts'', h3, h4⟩ := RecType.Graph.edge_choice_inv htr'
      rw [h2] at h3
      simp only [Option.some.injEq, RecType.Node.choice.injEq, true_and] at h3
      subst h3
      rw [hb] at h4
      cases h4
      exact hxy
    | «alias» x => exact absurd h1 (RecType.Graph.follow_ne_alias graph _ _ x)

/-- Soundness of the exploration: a `true` answer leaves a set of checked pairs closed under
successors and containing every pair that was seen or pending. -/
private theorem RecType.Graph.explore_sound {A C L : Type} [DecidableEq A]
    [DecidableEq C] [DecidableEq L] (graph graph' : RecType.Graph A C L) :
    ∀ (fuel : Nat) (work : List (Fin graph.size × Fin graph'.size)) (seen : List (Nat × Nat)),
      graph.explore graph' fuel work seen = true →
      (∀ a b, (a.val, b.val) ∈ seen → ∃ next, graph.pairCheck graph' a b = some next ∧
        ∀ pair ∈ next, (pair.1.val, pair.2.val) ∈ seen ∨ pair ∈ work) →
      ∃ seen' : List (Nat × Nat),
        (∀ a b, (a.val, b.val) ∈ seen' → ∃ next, graph.pairCheck graph' a b = some next ∧
          ∀ pair ∈ next, (pair.1.val, pair.2.val) ∈ seen') ∧
        ∀ pair : Fin graph.size × Fin graph'.size,
          ((pair.1.val, pair.2.val) ∈ seen ∨ pair ∈ work) → (pair.1.val, pair.2.val) ∈ seen'
  | 0, _, _, h, _ => by simp [RecType.Graph.explore] at h
  | _ + 1, [], seen, _, hinv => ⟨seen, fun a b hab => by
      obtain ⟨next, h1, h2⟩ := hinv a b hab
      exact ⟨next, h1, fun pair hp => (h2 pair hp).resolve_right (by simp)⟩,
      fun pair hp => hp.resolve_right (by simp)⟩
  | fuel + 1, (a, b) :: rest, seen, h, hinv => by
    simp only [RecType.Graph.explore] at h
    split at h
    · rename_i hcon
      have hmem : (a.val, b.val) ∈ seen := List.contains_iff_mem.1 hcon
      obtain ⟨seen', h1, h2⟩ := RecType.Graph.explore_sound graph graph' fuel rest seen h
        (fun x y hxy => by
          obtain ⟨next, hn1, hn2⟩ := hinv x y hxy
          refine ⟨next, hn1, fun pair hp => ?_⟩
          rcases hn2 pair hp with hp | hp
          · exact Or.inl hp
          · rcases List.mem_cons.1 hp with rfl | hp
            · exact Or.inl hmem
            · exact Or.inr hp)
      refine ⟨seen', h1, fun pair hp => ?_⟩
      rcases hp with hp | hp
      · exact h2 pair (Or.inl hp)
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact h2 _ (Or.inl hmem)
        · exact h2 pair (Or.inr hp)
    · split at h
      · cases h
      · rename_i next hnext
        obtain ⟨seen', h1, h2⟩ := RecType.Graph.explore_sound graph graph' fuel
          (next ++ rest) ((a.val, b.val) :: seen) h (fun x y hxy => by
            by_cases hk : (x.val, y.val) = (a.val, b.val)
            · simp only [Prod.mk.injEq] at hk
              obtain ⟨hx, hy⟩ := hk
              have hx' : x = a := Fin.ext hx
              have hy' : y = b := Fin.ext hy
              subst hx' hy'
              exact ⟨next, hnext, fun pair hp => Or.inr (List.mem_append_left _ hp)⟩
            · have hxy' : (x.val, y.val) ∈ seen := (List.mem_cons.1 hxy).resolve_left hk
              obtain ⟨next', hn1, hn2⟩ := hinv x y hxy'
              refine ⟨next', hn1, fun pair hp => ?_⟩
              rcases hn2 pair hp with hp | hp
              · exact Or.inl (List.mem_cons_of_mem _ hp)
              · rcases List.mem_cons.1 hp with rfl | hp
                · exact Or.inl List.mem_cons_self
                · exact Or.inr (List.mem_append_right _ hp))
        refine ⟨seen', h1, fun pair hp => ?_⟩
        rcases hp with hp | hp
        · exact h2 pair (Or.inl (List.mem_cons_of_mem _ hp))
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact h2 _ (Or.inl List.mem_cons_self)
          · exact h2 pair (Or.inr (List.mem_append_right _ hp))

/-- Recording a new pair as seen removes exactly that pair from the unseen ones. -/
private theorem RecType.Graph.card_unseen {A C L : Type}
    (graph graph' : RecType.Graph A C L) (seen : List (Nat × Nat))
    (a : Fin graph.size) (b : Fin graph'.size) (h : (a.val, b.val) ∉ seen) :
    (Finset.univ.filter (fun pair : Fin graph.size × Fin graph'.size =>
        (pair.1.val, pair.2.val) ∉ (a.val, b.val) :: seen)).card + 1 =
      (Finset.univ.filter (fun pair : Fin graph.size × Fin graph'.size =>
        (pair.1.val, pair.2.val) ∉ seen)).card := by
  have hmem : (a, b) ∈ Finset.univ.filter (fun pair : Fin graph.size × Fin graph'.size =>
      (pair.1.val, pair.2.val) ∉ seen) := by simpa using h
  rw [← Finset.card_erase_add_one hmem]
  congr 1
  apply congrArg
  ext pair
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, List.mem_cons,
    not_or]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hp => h1 (by rw [hp]), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun hp => h1 ?_, h2⟩
    simp only [Prod.mk.injEq] at hp
    exact Prod.ext (Fin.ext hp.1) (Fin.ext hp.2)

/-- Completeness of the exploration: from bisimilar pending pairs, with enough fuel for the
pending pairs and `bound` successors per unseen pair, the answer is `true`. -/
private theorem RecType.Graph.explore_complete {A C L : Type} [DecidableEq A]
    [DecidableEq C] [DecidableEq L] (graph graph' : RecType.Graph A C L) (bound : Nat)
    (hbound : ∀ a b next, graph.pairCheck graph' a b = some next → next.length ≤ bound) :
    ∀ (fuel : Nat) (work : List (Fin graph.size × Fin graph'.size)) (seen : List (Nat × Nat)),
      (∀ pair ∈ work, _root_.Cslib.LTS.Bisimilarity graph.obsLTS graph'.obsLTS pair.1 pair.2) →
      work.length + bound * (Finset.univ.filter (fun pair : Fin graph.size × Fin graph'.size =>
        (pair.1.val, pair.2.val) ∉ seen)).card < fuel →
      graph.explore graph' fuel work seen = true
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _, _, _ => rfl
  | fuel + 1, (a, b) :: rest, seen, hwork, hfuel => by
    simp only [RecType.Graph.explore]
    split
    · apply RecType.Graph.explore_complete graph graph' bound hbound fuel rest seen
        (fun pair hp => hwork pair (List.mem_cons_of_mem _ hp))
      simp only [List.length_cons] at hfuel
      omega
    · rename_i hcon
      have hnot : (a.val, b.val) ∉ seen := fun hm => hcon (List.contains_iff_mem.2 hm)
      obtain ⟨next, hnext, hbis⟩ :=
        RecType.Graph.pairCheck_of_bisimilar (hwork (a, b) List.mem_cons_self)
      rw [hnext]
      have hlen := hbound a b next hnext
      have hcard := RecType.Graph.card_unseen graph graph' seen a b hnot
      apply RecType.Graph.explore_complete graph graph' bound hbound fuel (next ++ rest)
        ((a.val, b.val) :: seen) (fun pair hp => by
          rcases List.mem_append.1 hp with hp | hp
          · exact hbis pair hp
          · exact hwork pair (List.mem_cons_of_mem _ hp))
      simp only [List.length_cons] at hfuel
      rw [List.length_append]
      rw [← hcard, Nat.mul_add, Nat.mul_one] at hfuel
      omega

/-- Choice nodes of the binding graph of a closed guarded type have fewer successors than the
graph has nodes. -/
private theorem RecType.length_choice_resolve {A C L : Type} {G : RecType A C L}
    (hc : G.Closed) (hg : G.Guarded) (position : Fin G.resolve.size) {head : C}
    {targets : List (L × Fin G.resolve.size)}
    (h : G.resolve.head position = some (.choice head targets)) :
    targets.length < G.resolve.size := by
  obtain ⟨target, node, c, c', hraw, -, hhead, -, -, -, hok⟩ :=
    RecType.head_resolve hc hg position
  rw [hhead] at h
  obtain ⟨d, -, -, -, hmatch⟩ := hok
  rw [hraw] at hmatch
  cases node with
  | choice ch ts =>
    simp only [RecType.Node.map, Option.some.injEq, RecType.Node.choice.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨_, -, -, hlen⟩ := hmatch
    rw [List.length_map]
    rw [RecType.length_rawNodes] at hlen
    exact hlen
  | «end» => simp [RecType.Node.map] at h
  | act hd x => simp [RecType.Node.map] at h
  | «alias» x => simp [RecType.Node.map] at h

/-- Every successful head check on two binding graphs of closed guarded types yields at most
as many successor pairs as the two graphs have nodes together. -/
private theorem RecType.length_pairCheck_resolve {A C L : Type} [DecidableEq A]
    [DecidableEq C] [DecidableEq L] {G G' : RecType A C L} (hc : G.Closed)
    (hg : G.Guarded) :
    ∀ a b next, G.resolve.pairCheck G'.resolve a b = some next →
      next.length ≤ G.resolve.size + G'.resolve.size := by
  intro a b next h
  have hn : G.resolve.size = G.nodeCount := rfl
  have h1 := G.nodeCount_pos
  rcases RecType.Graph.pairCheck_eq_some h with
    ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ | ⟨_, ts, ts', hts, -, -, rfl⟩
  · simp
  · simp
  · simp only [List.length_singleton]
    omega
  · have := RecType.length_choice_resolve hc hg a hts
    have := length_labelPairs_le ts ts'
    omega

/-- `treeEqB` decides the observation relation `TreeEq` on closed guarded recursive types;
it does not check label validity. -/
theorem RecType.treeEqB_iff {A C L : Type} [DecidableEq A] [DecidableEq C]
    [DecidableEq L] {G G' : RecType A C L} (hc : G.Closed) (hg : G.Guarded)
    (hc' : G'.Closed) (hg' : G'.Guarded) : G.treeEqB G' = true ↔ G.TreeEq G' := by
  have hG := RecType.resolve_adequate hc hg
  have hG' := RecType.resolve_adequate hc' hg'
  simp only [RecType.treeEqB]
  constructor
  · intro h
    obtain ⟨seen, hclosed, hroot⟩ := RecType.Graph.explore_sound _ _ _ _ _ h
      (fun a b hab => by simp at hab)
    have hbis : _root_.Cslib.LTS.Bisimilarity G.resolve.obsLTS G'.resolve.obsLTS
        G.resolve.root G'.resolve.root := by
      refine ⟨fun a b => (a.val, b.val) ∈ seen, hroot _ (Or.inr (List.mem_singleton.2 rfl)), ?_⟩
      intro a b hab obs
      obtain ⟨next, hnext, hsucc⟩ := hclosed a b hab
      refine ⟨fun a' htr => ?_, fun b' htr => ?_⟩
      · obtain ⟨b', h1, h2⟩ := RecType.Graph.pairCheck_forward hnext obs a' htr
        refine ⟨b', h1, ?_⟩
        rcases h2 with h2 | ⟨rfl, rfl⟩
        · exact hsucc _ h2
        · exact hab
      · obtain ⟨a', h1, h2⟩ := RecType.Graph.pairCheck_backward hnext obs b' htr
        refine ⟨a', h1, ?_⟩
        rcases h2 with h2 | ⟨rfl, rfl⟩
        · exact hsucc _ h2
        · exact hab
    exact _root_.Cslib.LTS.Bisimilarity.trans hG
      (_root_.Cslib.LTS.Bisimilarity.trans hbis (_root_.Cslib.LTS.Bisimilarity.symm hG'))
  · intro h
    have hbis := _root_.Cslib.LTS.Bisimilarity.trans (_root_.Cslib.LTS.Bisimilarity.symm hG)
      (_root_.Cslib.LTS.Bisimilarity.trans h hG')
    apply RecType.Graph.explore_complete _ _ _ (RecType.length_pairCheck_resolve hc hg)
    · intro pair hp
      rw [List.mem_singleton] at hp
      subst hp
      exact hbis
    · have hU := Finset.card_filter_le
        (Finset.univ : Finset (Fin G.resolve.size × Fin G'.resolve.size))
        (fun pair => (pair.1.val, pair.2.val) ∉ ([] : List (Nat × Nat)))
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hU
      have h1 : 0 < G.resolve.size * G'.resolve.size :=
        Nat.mul_pos G.nodeCount_pos G'.nodeCount_pos
      have h2 := Nat.mul_le_mul_left (G.resolve.size + G'.resolve.size) hU
      have h3 : G.resolve.size * G'.resolve.size * (G.resolve.size + G'.resolve.size + 1) =
          (G.resolve.size + G'.resolve.size) * (G.resolve.size * G'.resolve.size) +
            G.resolve.size * G'.resolve.size := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (G.resolve.size * G'.resolve.size)]
      rw [List.length_singleton, h3]
      omega

/-! ## Global and local types

`RecGlobalType` and `RecLocalType` are instances of `RecType`. A global message has the head
`(sender, receiver, payload)` and a global choice the head `(sender, receiver)`. A local
action has the head `(direction, peer, payload)` and a local choice the head `(direction,
peer)`, with direction `true` for a send or a select and `false` for a receive or a branch.
The constructors below give the source syntax for these heads; every operation and theorem
on `RecType` applies to both. -/

/-- Recursive global type over participants `P`, payload sorts `S` and choice labels `L`:
`RecType` with message heads `(sender, receiver, payload)` and choice heads
`(sender, receiver)`. -/
abbrev RecGlobalType (P S L : Type) : Type := RecType (P × P × S) (P × P) L

/-- Ordered association list of labelled recursive global continuations. -/
abbrev RecGlobalType.Branches (P S L : Type) : Type := RecType.Branches (P × P × S) (P × P) L

/-- Recursive local type over peers `P`, payload sorts `S` and labels `L`: `RecType`
with action heads `(direction, peer, payload)` and choice heads `(direction, peer)`; the
direction is `true` for a send or a select and `false` for a receive or a branch. -/
abbrev RecLocalType (P S L : Type) : Type := RecType (Bool × P × S) (Bool × P) L

/-- Ordered association list of labelled recursive local continuations. -/
abbrev RecLocalType.Branches (P S L : Type) : Type := RecType.Branches (Bool × P × S) (Bool × P) L

instance RecGlobalType.instDecidableEq {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] : DecidableEq (RecGlobalType P S L) :=
  inferInstanceAs (DecidableEq (RecType (P × P × S) (P × P) L))

instance RecLocalType.instDecidableEq {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] : DecidableEq (RecLocalType P S L) :=
  inferInstanceAs (DecidableEq (RecType (Bool × P × S) (Bool × P) L))

@[match_pattern] abbrev RecGlobalType.end {P S L : Type} : RecGlobalType P S L := RecType.end

@[match_pattern] abbrev RecGlobalType.msg {P S L : Type} (sender receiver : P) (payload : S)
    (next : RecGlobalType P S L) : RecGlobalType P S L :=
  RecType.act (sender, receiver, payload) next

@[match_pattern] abbrev RecGlobalType.choice {P S L : Type} (sender receiver : P)
    (branches : RecGlobalType.Branches P S L) : RecGlobalType P S L :=
  RecType.choice (sender, receiver) branches

@[match_pattern] abbrev RecGlobalType.mu {P S L : Type} (body : RecGlobalType P S L) :
    RecGlobalType P S L :=
  RecType.mu body

@[match_pattern] abbrev RecGlobalType.var {P S L : Type} (index : Nat) : RecGlobalType P S L :=
  RecType.var index

@[match_pattern] abbrev RecGlobalType.Branches.nil {P S L : Type} :
    RecGlobalType.Branches P S L :=
  RecType.Branches.nil

@[match_pattern] abbrev RecGlobalType.Branches.cons {P S L : Type} (label : L)
    (head : RecGlobalType P S L) (tail : RecGlobalType.Branches P S L) :
    RecGlobalType.Branches P S L :=
  RecType.Branches.cons label head tail

@[match_pattern] abbrev RecLocalType.end {P S L : Type} : RecLocalType P S L := RecType.end

@[match_pattern] abbrev RecLocalType.send {P S L : Type} (peer : P) (payload : S)
    (next : RecLocalType P S L) : RecLocalType P S L :=
  RecType.act (true, peer, payload) next

@[match_pattern] abbrev RecLocalType.recv {P S L : Type} (peer : P) (payload : S)
    (next : RecLocalType P S L) : RecLocalType P S L :=
  RecType.act (false, peer, payload) next

@[match_pattern] abbrev RecLocalType.select {P S L : Type} (peer : P)
    (branches : RecLocalType.Branches P S L) : RecLocalType P S L :=
  RecType.choice (true, peer) branches

@[match_pattern] abbrev RecLocalType.branch {P S L : Type} (peer : P)
    (branches : RecLocalType.Branches P S L) : RecLocalType P S L :=
  RecType.choice (false, peer) branches

@[match_pattern] abbrev RecLocalType.mu {P S L : Type} (body : RecLocalType P S L) :
    RecLocalType P S L :=
  RecType.mu body

@[match_pattern] abbrev RecLocalType.var {P S L : Type} (index : Nat) : RecLocalType P S L :=
  RecType.var index

@[match_pattern] abbrev RecLocalType.Branches.nil {P S L : Type} :
    RecLocalType.Branches P S L :=
  RecType.Branches.nil

@[match_pattern] abbrev RecLocalType.Branches.cons {P S L : Type} (label : L)
    (head : RecLocalType P S L) (tail : RecLocalType.Branches P S L) :
    RecLocalType.Branches P S L :=
  RecType.Branches.cons label head tail

@[match_pattern] abbrev RecType.msg {P S L : Type} (sender receiver : P) (payload : S)
    (next : RecGlobalType P S L) : RecGlobalType P S L :=
  RecType.act (sender, receiver, payload) next

@[match_pattern] abbrev RecType.send {P S L : Type} (peer : P) (payload : S)
    (next : RecLocalType P S L) : RecLocalType P S L :=
  RecType.act (true, peer, payload) next

@[match_pattern] abbrev RecType.recv {P S L : Type} (peer : P) (payload : S)
    (next : RecLocalType P S L) : RecLocalType P S L :=
  RecType.act (false, peer, payload) next

@[match_pattern] abbrev RecType.select {P S L : Type} (peer : P)
    (branches : RecLocalType.Branches P S L) : RecLocalType P S L :=
  RecType.choice (true, peer) branches

@[match_pattern] abbrev RecType.branch {P S L : Type} (peer : P)
    (branches : RecLocalType.Branches P S L) : RecLocalType P S L :=
  RecType.choice (false, peer) branches

/-- Observations of recursive global types. -/
abbrev RecGlobalType.Obs (P S L : Type) : Type := RecType.Obs (P × P × S) (P × P) L

/-- Observations of recursive local types. -/
abbrev RecLocalType.Obs (P S L : Type) : Type := RecType.Obs (Bool × P × S) (Bool × P) L

@[match_pattern] abbrev RecGlobalType.Obs.done {P S L : Type} : RecGlobalType.Obs P S L :=
  RecType.Obs.done

@[match_pattern] abbrev RecGlobalType.Obs.msg {P S L : Type} (sender receiver : P)
    (payload : S) : RecGlobalType.Obs P S L :=
  RecType.Obs.act (sender, receiver, payload)

@[match_pattern] abbrev RecGlobalType.Obs.choiceHead {P S L : Type} (sender receiver : P) :
    RecGlobalType.Obs P S L :=
  RecType.Obs.choiceHead (sender, receiver)

@[match_pattern] abbrev RecGlobalType.Obs.choice {P S L : Type} (sender receiver : P)
    (label : L) : RecGlobalType.Obs P S L :=
  RecType.Obs.choice (sender, receiver) label

@[match_pattern] abbrev RecLocalType.Obs.done {P S L : Type} : RecLocalType.Obs P S L :=
  RecType.Obs.done

@[match_pattern] abbrev RecLocalType.Obs.send {P S L : Type} (peer : P) (payload : S) :
    RecLocalType.Obs P S L :=
  RecType.Obs.act (true, peer, payload)

@[match_pattern] abbrev RecLocalType.Obs.recv {P S L : Type} (peer : P) (payload : S) :
    RecLocalType.Obs P S L :=
  RecType.Obs.act (false, peer, payload)

@[match_pattern] abbrev RecLocalType.Obs.selectHead {P S L : Type} (peer : P) :
    RecLocalType.Obs P S L :=
  RecType.Obs.choiceHead (true, peer)

@[match_pattern] abbrev RecLocalType.Obs.branchHead {P S L : Type} (peer : P) :
    RecLocalType.Obs P S L :=
  RecType.Obs.choiceHead (false, peer)

@[match_pattern] abbrev RecLocalType.Obs.select {P S L : Type} (peer : P) (label : L) :
    RecLocalType.Obs P S L :=
  RecType.Obs.choice (true, peer) label

@[match_pattern] abbrev RecLocalType.Obs.branch {P S L : Type} (peer : P) (label : L) :
    RecLocalType.Obs P S L :=
  RecType.Obs.choice (false, peer) label

@[match_pattern] abbrev RecType.Obs.msg {P S L : Type} (sender receiver : P) (payload : S) :
    RecGlobalType.Obs P S L :=
  RecType.Obs.act (sender, receiver, payload)

@[match_pattern] abbrev RecType.Obs.send {P S L : Type} (peer : P) (payload : S) :
    RecLocalType.Obs P S L :=
  RecType.Obs.act (true, peer, payload)

@[match_pattern] abbrev RecType.Obs.recv {P S L : Type} (peer : P) (payload : S) :
    RecLocalType.Obs P S L :=
  RecType.Obs.act (false, peer, payload)

@[match_pattern] abbrev RecType.Obs.selectHead {P S L : Type} (peer : P) :
    RecLocalType.Obs P S L :=
  RecType.Obs.choiceHead (true, peer)

@[match_pattern] abbrev RecType.Obs.branchHead {P S L : Type} (peer : P) :
    RecLocalType.Obs P S L :=
  RecType.Obs.choiceHead (false, peer)

@[match_pattern] abbrev RecType.Obs.select {P S L : Type} (peer : P) (label : L) :
    RecLocalType.Obs P S L :=
  RecType.Obs.choice (true, peer) label

@[match_pattern] abbrev RecType.Obs.branch {P S L : Type} (peer : P) (label : L) :
    RecLocalType.Obs P S L :=
  RecType.Obs.choice (false, peer) label

/-- Nodes of global binding graphs. -/
abbrev RecGlobalType.Node (P S L I : Type) : Type := RecType.Node (P × P × S) (P × P) L I

/-- Nodes of local binding graphs. -/
abbrev RecLocalType.Node (P S L I : Type) : Type := RecType.Node (Bool × P × S) (Bool × P) L I

@[match_pattern] abbrev RecType.Node.msg {P S L I : Type} (sender receiver : P) (payload : S)
    (next : I) : RecGlobalType.Node P S L I :=
  RecType.Node.act (sender, receiver, payload) next

/-- Global binding graphs. -/
abbrev RecGlobalType.Graph (P S L : Type) : Type := RecType.Graph (P × P × S) (P × P) L

/-- Local binding graphs. -/
abbrev RecLocalType.Graph (P S L : Type) : Type := RecType.Graph (Bool × P × S) (Bool × P) L

@[match_pattern] abbrev RecGlobalType.Node.msg {P S L I : Type} (sender receiver : P)
    (payload : S) (next : I) : RecGlobalType.Node P S L I :=
  RecType.Node.act (sender, receiver, payload) next

@[match_pattern] abbrev RecGlobalType.Node.choice {P S L I : Type} (sender receiver : P)
    (branches : List (L × I)) : RecGlobalType.Node P S L I :=
  RecType.Node.choice (sender, receiver) branches

@[match_pattern] abbrev RecLocalType.Node.send {P S L I : Type} (peer : P) (payload : S)
    (next : I) : RecLocalType.Node P S L I :=
  RecType.Node.act (true, peer, payload) next

@[match_pattern] abbrev RecLocalType.Node.recv {P S L I : Type} (peer : P) (payload : S)
    (next : I) : RecLocalType.Node P S L I :=
  RecType.Node.act (false, peer, payload) next

@[match_pattern] abbrev RecLocalType.Node.select {P S L I : Type} (peer : P)
    (branches : List (L × I)) : RecLocalType.Node P S L I :=
  RecType.Node.choice (true, peer) branches

@[match_pattern] abbrev RecLocalType.Node.branch {P S L I : Type} (peer : P)
    (branches : List (L × I)) : RecLocalType.Node P S L I :=
  RecType.Node.choice (false, peer) branches

@[match_pattern] abbrev RecType.Node.send {P S L I : Type} (peer : P) (payload : S)
    (next : I) : RecLocalType.Node P S L I :=
  RecType.Node.act (true, peer, payload) next

@[match_pattern] abbrev RecType.Node.recv {P S L I : Type} (peer : P) (payload : S)
    (next : I) : RecLocalType.Node P S L I :=
  RecType.Node.act (false, peer, payload) next

@[match_pattern] abbrev RecType.Node.select {P S L I : Type} (peer : P)
    (branches : List (L × I)) : RecLocalType.Node P S L I :=
  RecType.Node.choice (true, peer) branches

@[match_pattern] abbrev RecType.Node.branch {P S L I : Type} (peer : P)
    (branches : List (L × I)) : RecLocalType.Node P S L I :=
  RecType.Node.choice (false, peer) branches

namespace RecGlobalType
export RecType (closed_hnf closed_unfold guarded_hnf guarded_unfold hnf_ne_mu hnf_ne_var
  labelsCheck_iff labelsValid_unfold obsLTS resolve_adequate treeEqB_iff treeEq_equivalence
  treeEq_hnf treeEq_iff_head treeEq_unfold)
end RecGlobalType

namespace RecLocalType
export RecType (closed_hnf closed_unfold guarded_hnf guarded_unfold hnf_ne_mu hnf_ne_var
  labelsCheck_iff labelsValid_unfold obsLTS resolve_adequate treeEqB_iff treeEq_equivalence
  treeEq_hnf treeEq_iff_head treeEq_unfold)
end RecLocalType

namespace RecGlobalType.TreeEq
export RecType.TreeEq (coind refl symm trans)
end RecGlobalType.TreeEq

namespace RecLocalType.TreeEq
export RecType.TreeEq (coind refl symm trans)
end RecLocalType.TreeEq

namespace RecGlobalType.Node
export RecType.Node (map)
end RecGlobalType.Node

namespace RecLocalType.Node
export RecType.Node (map)
end RecLocalType.Node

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

mutual
/-- Embedded finite global types have no recursion variable. -/
private theorem GlobalType.closedAt_toRec {P S L : Type} :
    ∀ (G : GlobalType P S L) (bound : Nat), G.toRec.closedAt bound = true
  | .end, _ => rfl
  | .msg _ _ _ next, bound => GlobalType.closedAt_toRec next bound
  | .choice _ _ branches, bound => GlobalType.Branches.closedAt_toRec branches bound

/-- Embedded finite global branch lists have no recursion variable. -/
private theorem GlobalType.Branches.closedAt_toRec {P S L : Type} :
    ∀ (branches : GlobalType.Branches P S L) (bound : Nat),
      branches.toRec.closedAt bound = true
  | .nil, _ => rfl
  | .cons _ head tail, bound => by
    change head.toRec.closedAt bound && tail.toRec.closedAt bound = true
    rw [GlobalType.closedAt_toRec head bound, GlobalType.Branches.closedAt_toRec tail bound]
    rfl
end

mutual
/-- Embedded finite global types are guarded at every count. -/
private theorem GlobalType.guardedAt_toRec {P S L : Type} :
    ∀ (G : GlobalType P S L) (entered : Nat), G.toRec.guardedAt entered = true
  | .end, _ => rfl
  | .msg _ _ _ next, _ => GlobalType.guardedAt_toRec next 0
  | .choice _ _ branches, _ => GlobalType.Branches.guardedAt_toRec branches

/-- Embedded finite global branch lists are guarded. -/
private theorem GlobalType.Branches.guardedAt_toRec {P S L : Type} :
    ∀ (branches : GlobalType.Branches P S L), branches.toRec.guardedAt = true
  | .nil => rfl
  | .cons _ head tail => by
    change head.toRec.guardedAt 0 && tail.toRec.guardedAt = true
    rw [GlobalType.guardedAt_toRec head 0, GlobalType.Branches.guardedAt_toRec tail]
    rfl
end

/-- Embedded finite global types are closed. -/
theorem GlobalType.toRec_closed {P S L : Type} (G : GlobalType P S L) : G.toRec.Closed := by
  exact GlobalType.closedAt_toRec G 0

/-- Embedded finite global types are guarded. -/
theorem GlobalType.toRec_guarded {P S L : Type} (G : GlobalType P S L) : G.toRec.Guarded := by
  exact GlobalType.guardedAt_toRec G 0

mutual
/-- The embedding keeps the labels of a branch list. -/
theorem GlobalType.Branches.labels_toRec {P S L : Type} :
    ∀ (branches : GlobalType.Branches P S L), branches.toRec.labels = branches.labels
  | .nil => rfl
  | .cons label _ tail => by
    change (RecGlobalType.Branches.cons label _ tail.toRec).labels = _
    rw [RecType.Branches.labels_cons, GlobalType.Branches.labels_toRec tail]
    simp [GlobalType.Branches.labels, GlobalType.Branches.entries]
end

mutual
/-- The embedding is label-valid exactly for label-well-formed finite global types. -/
private theorem GlobalType.labelsValid_toRec_iff_aux {P S L : Type} :
    ∀ (G : GlobalType P S L), G.toRec.LabelsValid ↔ G.LabelsWellFormed
  | .end => ⟨fun _ => .end, fun _ => .end⟩
  | .msg _ _ _ next => by
    have ih := GlobalType.labelsValid_toRec_iff_aux next
    constructor
    · intro h
      cases h with
      | act h => exact .msg (ih.1 h)
    · intro h
      cases h with
      | msg h => exact .act (ih.2 h)
  | .choice _ _ branches => by
    have ih := GlobalType.Branches.labelsValid_toRec_iff_aux branches
    have hnil : branches.toRec = .nil ↔ branches = .nil := by
      cases branches with
      | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | cons _ _ _ => exact ⟨fun h => by simp [GlobalType.Branches.toRec] at h,
          fun h => by cases h⟩
    constructor
    · intro h
      cases h with
      | choice hne h => exact .choice (fun h' => hne (hnil.2 h')) (ih.1 h)
    · intro h
      cases h with
      | choice hne h => exact .choice (fun h' => hne (hnil.1 h')) (ih.2 h)

/-- The embedding is label-valid exactly for label-well-formed finite branch lists. -/
private theorem GlobalType.Branches.labelsValid_toRec_iff_aux {P S L : Type} :
    ∀ (branches : GlobalType.Branches P S L),
      branches.toRec.LabelsValid ↔ branches.LabelsWellFormed
  | .nil => ⟨fun _ => .nil, fun _ => .nil⟩
  | .cons label head tail => by
    have ih := GlobalType.labelsValid_toRec_iff_aux head
    have ih' := GlobalType.Branches.labelsValid_toRec_iff_aux tail
    have hl := GlobalType.Branches.labels_toRec tail
    constructor
    · intro h
      cases h with
      | cons hl' hh ht => exact .cons (hl ▸ hl') (ih.1 hh) (ih'.1 ht)
    · intro h
      cases h with
      | cons hl' hh ht => exact .cons (hl ▸ hl') (ih.2 hh) (ih'.2 ht)
end

/-- The embedding is label-valid exactly for label-well-formed finite global types. -/
theorem GlobalType.labelsValid_toRec_iff {P S L : Type} (G : GlobalType P S L) :
    G.toRec.LabelsValid ↔ G.LabelsWellFormed := by
  exact GlobalType.labelsValid_toRec_iff_aux G

mutual
/-- Embedded finite local types have no recursion variable. -/
private theorem LocalType.closedAt_toRec {P S L : Type} :
    ∀ (T : LocalType P S L) (bound : Nat), T.toRec.closedAt bound = true
  | .end, _ => rfl
  | .send _ _ next, bound => LocalType.closedAt_toRec next bound
  | .recv _ _ next, bound => LocalType.closedAt_toRec next bound
  | .select _ branches, bound => LocalType.Branches.closedAt_toRec branches bound
  | .branch _ branches, bound => LocalType.Branches.closedAt_toRec branches bound

/-- Embedded finite local branch lists have no recursion variable. -/
private theorem LocalType.Branches.closedAt_toRec {P S L : Type} :
    ∀ (branches : LocalType.Branches P S L) (bound : Nat),
      branches.toRec.closedAt bound = true
  | .nil, _ => rfl
  | .cons _ head tail, bound => by
    change head.toRec.closedAt bound && tail.toRec.closedAt bound = true
    rw [LocalType.closedAt_toRec head bound, LocalType.Branches.closedAt_toRec tail bound]
    rfl
end

mutual
/-- Embedded finite local types are guarded at every count. -/
private theorem LocalType.guardedAt_toRec {P S L : Type} :
    ∀ (T : LocalType P S L) (entered : Nat), T.toRec.guardedAt entered = true
  | .end, _ => rfl
  | .send _ _ next, _ => LocalType.guardedAt_toRec next 0
  | .recv _ _ next, _ => LocalType.guardedAt_toRec next 0
  | .select _ branches, _ => LocalType.Branches.guardedAt_toRec branches
  | .branch _ branches, _ => LocalType.Branches.guardedAt_toRec branches

/-- Embedded finite local branch lists are guarded. -/
private theorem LocalType.Branches.guardedAt_toRec {P S L : Type} :
    ∀ (branches : LocalType.Branches P S L), branches.toRec.guardedAt = true
  | .nil => rfl
  | .cons _ head tail => by
    change head.toRec.guardedAt 0 && tail.toRec.guardedAt = true
    rw [LocalType.guardedAt_toRec head 0, LocalType.Branches.guardedAt_toRec tail]
    rfl
end

/-- Embedded finite local types are closed. -/
theorem LocalType.toRec_closed {P S L : Type} (T : LocalType P S L) : T.toRec.Closed := by
  exact LocalType.closedAt_toRec T 0

/-- Embedded finite local types are guarded. -/
theorem LocalType.toRec_guarded {P S L : Type} (T : LocalType P S L) : T.toRec.Guarded := by
  exact LocalType.guardedAt_toRec T 0

/-- Labels of a finite `cons` branch list. -/
private theorem LocalType.Branches.labels_cons {P S L : Type} (label : L)
    (head : LocalType P S L) (tail : LocalType.Branches P S L) :
    (LocalType.Branches.cons label head tail).labels = label :: tail.labels := by
  simp [LocalType.Branches.labels, LocalType.Branches.entries]

/-- A label found by `lookup` in a finite branch list is among the labels. -/
private theorem LocalType.Branches.mem_labels_of_lookup {P S L : Type} [DecidableEq L] :
    ∀ (branches : LocalType.Branches P S L) (label : L) (next : LocalType P S L),
      branches.lookup label = some next → label ∈ branches.labels
  | .nil, _, _, h => by simp [LocalType.Branches.lookup] at h
  | .cons entryLabel _ tail, label, next, h => by
    rw [LocalType.Branches.labels_cons]
    by_cases hl : label = entryLabel
    · exact List.mem_cons.2 (Or.inl hl)
    · have h' : tail.lookup label = some next := by
        simpa [LocalType.Branches.lookup, hl] using h
      exact List.mem_cons.2
        (Or.inr (LocalType.Branches.mem_labels_of_lookup tail label next h'))

/-- Every label of a finite branch list has a continuation found by `lookup`. -/
private theorem LocalType.Branches.lookup_of_mem_labels {P S L : Type} [DecidableEq L] :
    ∀ (branches : LocalType.Branches P S L) (label : L), label ∈ branches.labels →
      ∃ next, branches.lookup label = some next
  | .nil, _, h => by simp [LocalType.Branches.labels, LocalType.Branches.entries] at h
  | .cons entryLabel head tail, label, h => by
    rw [LocalType.Branches.labels_cons] at h
    by_cases hl : label = entryLabel
    · exact ⟨head, by simp [LocalType.Branches.lookup, hl]⟩
    · obtain ⟨next, hn⟩ := LocalType.Branches.lookup_of_mem_labels tail label
        ((List.mem_cons.1 h).resolve_left hl)
      exact ⟨next, by simpa [LocalType.Branches.lookup, hl] using hn⟩

/-- Well-formed finite branch lists have distinct labels. -/
private theorem LocalType.Branches.labels_nodup_of_wellFormed {P S L : Type} :
    ∀ (branches : LocalType.Branches P S L), branches.WellFormed → branches.labels.Nodup
  | .nil, _ => by simp [LocalType.Branches.labels, LocalType.Branches.entries]
  | .cons _ _ tail, h => by
    cases h with
    | cons hl _ ht =>
      rw [LocalType.Branches.labels_cons]
      exact List.nodup_cons.2 ⟨hl, LocalType.Branches.labels_nodup_of_wellFormed tail ht⟩

/-- Continuations of well-formed finite branch lists are well formed. -/
private theorem LocalType.Branches.wellFormed_of_lookup {P S L : Type} [DecidableEq L] :
    ∀ (branches : LocalType.Branches P S L) (label : L) (next : LocalType P S L),
      branches.WellFormed → branches.lookup label = some next → next.WellFormed
  | .nil, _, _, _, h => by simp [LocalType.Branches.lookup] at h
  | .cons entryLabel _ tail, label, next, hw, h => by
    cases hw with
    | cons _ hh ht =>
      by_cases hl : label = entryLabel
      · simp only [LocalType.Branches.lookup, hl, ↓reduceIte, Option.some.injEq] at h
        exact h ▸ hh
      · simp only [LocalType.Branches.lookup, hl, ↓reduceIte] at h
        exact LocalType.Branches.wellFormed_of_lookup tail label next ht h

/-- Erasing a label does not change the other lookups. -/
private theorem LocalType.Branches.lookup_eraseLabel {P S L : Type} [DecidableEq L] :
    ∀ (branches : LocalType.Branches P S L) (label other : L), other ≠ label →
      (branches.eraseLabel label).lookup other = branches.lookup other
  | .nil, _, _, _ => rfl
  | .cons entryLabel head tail, label, other, hne => by
    by_cases h1 : label = entryLabel
    · subst h1
      simp [LocalType.Branches.eraseLabel, LocalType.Branches.lookup, hne]
    · simp only [LocalType.Branches.eraseLabel, h1, ↓reduceIte, LocalType.Branches.lookup]
      split
      · rfl
      · exact LocalType.Branches.lookup_eraseLabel tail label other hne

/-- Labels after erasing a label from a list with distinct labels. -/
private theorem LocalType.Branches.mem_labels_eraseLabel {P S L : Type} [DecidableEq L] :
    ∀ (branches : LocalType.Branches P S L) (label other : L), branches.labels.Nodup →
      (other ∈ (branches.eraseLabel label).labels ↔ other ≠ label ∧ other ∈ branches.labels)
  | .nil, _, _, _ => by simp [LocalType.Branches.eraseLabel, LocalType.Branches.labels,
      LocalType.Branches.entries]
  | .cons entryLabel head tail, label, other, hn => by
    rw [LocalType.Branches.labels_cons] at hn
    obtain ⟨hnot, hn'⟩ := List.nodup_cons.1 hn
    by_cases h1 : label = entryLabel
    · subst h1
      simp only [LocalType.Branches.eraseLabel, ↓reduceIte, LocalType.Branches.labels_cons,
        List.mem_cons]
      constructor
      · intro hm
        exact ⟨fun he => hnot (he ▸ hm), Or.inr hm⟩
      · rintro ⟨hne, hm | hm⟩
        · exact absurd hm hne
        · exact hm
    · simp only [LocalType.Branches.eraseLabel, h1, ↓reduceIte, LocalType.Branches.labels_cons,
        List.mem_cons, LocalType.Branches.mem_labels_eraseLabel tail label other hn']
      constructor
      · rintro (rfl | ⟨hne, hm⟩)
        · exact ⟨fun he => h1 he.symm, Or.inl rfl⟩
        · exact ⟨hne, Or.inr hm⟩
      · rintro ⟨hne, rfl | hm⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hm⟩

/-- Erasing a label keeps the labels distinct. -/
private theorem LocalType.Branches.labels_nodup_eraseLabel {P S L : Type} [DecidableEq L] :
    ∀ (branches : LocalType.Branches P S L) (label : L), branches.labels.Nodup →
      (branches.eraseLabel label).labels.Nodup
  | .nil, _, _ => by simp [LocalType.Branches.eraseLabel, LocalType.Branches.labels,
      LocalType.Branches.entries]
  | .cons entryLabel head tail, label, hn => by
    rw [LocalType.Branches.labels_cons] at hn
    obtain ⟨hnot, hn'⟩ := List.nodup_cons.1 hn
    by_cases h1 : label = entryLabel
    · subst h1
      simpa [LocalType.Branches.eraseLabel] using hn'
    · simp only [LocalType.Branches.eraseLabel, h1, ↓reduceIte, LocalType.Branches.labels_cons]
      refine List.nodup_cons.2 ⟨fun hm => hnot ?_,
        LocalType.Branches.labels_nodup_eraseLabel tail label hn'⟩
      exact ((LocalType.Branches.mem_labels_eraseLabel tail label entryLabel hn').1 hm).2

/-- Brace equality of branch lists with distinct labels: the same label set, and brace-equal
continuations under every label. -/
private theorem LocalType.Branches.braceEq_iff {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] :
    ∀ (branches branches' : LocalType.Branches P S L), branches.labels.Nodup →
      branches'.labels.Nodup →
      (branches.braceEq branches' = true ↔
        (∀ label, label ∈ branches.labels ↔ label ∈ branches'.labels) ∧
          ∀ label next next', branches.lookup label = some next →
            branches'.lookup label = some next' → next.braceEq next' = true)
  | .nil, .nil, _, _ => by
    simp [LocalType.Branches.braceEq, LocalType.Branches.lookup]
  | .nil, .cons label' head' tail', _, _ => by
    simp only [LocalType.Branches.braceEq, Bool.false_eq_true, false_iff, not_and]
    intro hlab
    have := (hlab label').2 (by rw [LocalType.Branches.labels_cons]; exact List.mem_cons_self)
    simp [LocalType.Branches.labels, LocalType.Branches.entries] at this
  | .cons label head tail, branches', hn, hn' => by
    have hn0 := hn
    rw [LocalType.Branches.labels_cons] at hn0
    obtain ⟨hnot, hnt⟩ := List.nodup_cons.1 hn0
    have ih := LocalType.Branches.braceEq_iff tail (branches'.eraseLabel label) hnt
      (LocalType.Branches.labels_nodup_eraseLabel branches' label hn')
    have herase := LocalType.Branches.mem_labels_eraseLabel branches' label
    simp only [LocalType.Branches.braceEq]
    cases hlk : branches'.lookup label with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro hlab
      obtain ⟨x, hx⟩ := LocalType.Branches.lookup_of_mem_labels branches' label
        ((hlab label).1 (by rw [LocalType.Branches.labels_cons]; exact List.mem_cons_self))
      rw [hlk] at hx
      cases hx
    | some head' =>
      rw [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hh, hlab, hcont⟩
        refine ⟨fun other => ?_, fun other x x' hx hx' => ?_⟩
        · rw [LocalType.Branches.labels_cons]
          constructor
          · intro hm
            rcases List.mem_cons.1 hm with rfl | hm
            · exact LocalType.Branches.mem_labels_of_lookup _ _ _ hlk
            · exact ((herase other hn').1 ((hlab other).1 hm)).2
          · intro hm
            by_cases he : other = label
            · exact he ▸ List.mem_cons_self
            · exact List.mem_cons_of_mem _ ((hlab other).2 ((herase other hn').2 ⟨he, hm⟩))
        · by_cases he : other = label
          · subst he
            simp only [LocalType.Branches.lookup, ↓reduceIte, Option.some.injEq] at hx
            rw [hlk] at hx'
            cases hx'
            subst hx
            exact hh
          · simp only [LocalType.Branches.lookup, he, ↓reduceIte] at hx
            exact hcont other x x' hx
              (by rw [LocalType.Branches.lookup_eraseLabel _ _ _ he]; exact hx')
      · rintro ⟨hlab, hcont⟩
        refine ⟨hcont label head head' (by simp [LocalType.Branches.lookup]) hlk,
          fun other => ?_, fun other x x' hx hx' => ?_⟩
        · constructor
          · intro hm
            have hne : other ≠ label := fun he => hnot (he ▸ hm)
            exact (herase other hn').2 ⟨hne, (hlab other).1
              (by rw [LocalType.Branches.labels_cons]; exact List.mem_cons_of_mem _ hm)⟩
          · intro hm
            obtain ⟨hne, hm'⟩ := (herase other hn').1 hm
            have := (hlab other).2 hm'
            rw [LocalType.Branches.labels_cons] at this
            exact (List.mem_cons.1 this).resolve_left hne
        · have hne : other ≠ label :=
            fun he => hnot (he ▸ LocalType.Branches.mem_labels_of_lookup _ _ _ hx)
          rw [LocalType.Branches.lookup_eraseLabel _ _ _ hne] at hx'
          exact hcont other x x' (by simp [LocalType.Branches.lookup, hne, hx]) hx'

mutual
/-- The embedding keeps the labels of a finite local branch list. -/
theorem LocalType.Branches.labels_toRec {P S L : Type} :
    ∀ (branches : LocalType.Branches P S L), branches.toRec.labels = branches.labels
  | .nil => rfl
  | .cons label _ tail => by
    change (RecLocalType.Branches.cons label _ tail.toRec).labels = _
    rw [RecType.Branches.labels_cons, LocalType.Branches.labels_toRec tail,
      LocalType.Branches.labels_cons]
end

/-- The embedding commutes with `lookup`. -/
theorem LocalType.Branches.lookup_toRec {P S L : Type} [DecidableEq L] :
    ∀ (branches : LocalType.Branches P S L) (label : L),
      branches.toRec.lookup label = (branches.lookup label).map LocalType.toRec
  | .nil, _ => rfl
  | .cons entryLabel _ tail, label => by
    change (RecLocalType.Branches.cons entryLabel _ tail.toRec).lookup label = _
    by_cases hl : label = entryLabel
    · simp [RecType.Branches.lookup, LocalType.Branches.lookup, hl]
    · simp only [RecType.Branches.lookup, LocalType.Branches.lookup, hl, ↓reduceIte]
      exact LocalType.Branches.lookup_toRec tail label

/-- An embedded finite local type is its own head normal form. -/
theorem LocalType.hnf_toRec {P S L : Type} (T : LocalType P S L) :
    T.toRec.hnf = T.toRec := by
  apply RecType.hnf_of_leadingMus_eq_zero
  cases T <;> rfl

mutual
/-- For well-formed finite local types, regular-tree equality of the embeddings is brace
equality, by structural recursion on the first type. -/
private theorem LocalType.treeEq_toRec_iff_aux {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] :
    ∀ (T T' : LocalType P S L), T.WellFormed → T'.WellFormed →
      (T.toRec.TreeEq T'.toRec ↔ T.braceEq T' = true)
  | .end, T', _, _ => by
    rw [RecType.treeEq_iff_head (LocalType.toRec_closed _) (LocalType.toRec_guarded _)
      (LocalType.toRec_closed T') (LocalType.toRec_guarded T'), LocalType.hnf_toRec,
      LocalType.hnf_toRec]
    cases T' with
    | «end» => exact ⟨fun _ => rfl, fun _ => .done⟩
    | _ => exact ⟨fun h => (by cases h), fun h => (by simp [LocalType.braceEq] at h)⟩
  | .send peer payload next, T', hT, hT' => by
    rw [RecType.treeEq_iff_head (LocalType.toRec_closed _) (LocalType.toRec_guarded _)
      (LocalType.toRec_closed T') (LocalType.toRec_guarded T'), LocalType.hnf_toRec,
      LocalType.hnf_toRec]
    cases T' with
    | send peer' payload' next' =>
      have ih := LocalType.treeEq_toRec_iff_aux next next' (by cases hT; assumption)
        (by cases hT'; assumption)
      simp only [LocalType.toRec, LocalType.braceEq, Bool.and_eq_true, beq_iff_eq]
      constructor
      · intro h
        cases h with
        | act h => exact ⟨⟨rfl, rfl⟩, ih.1 h⟩
      · rintro ⟨⟨rfl, rfl⟩, h⟩
        exact .act (ih.2 h)
    | _ => exact ⟨fun h => (by cases h), fun h => (by simp [LocalType.braceEq] at h)⟩
  | .recv peer payload next, T', hT, hT' => by
    rw [RecType.treeEq_iff_head (LocalType.toRec_closed _) (LocalType.toRec_guarded _)
      (LocalType.toRec_closed T') (LocalType.toRec_guarded T'), LocalType.hnf_toRec,
      LocalType.hnf_toRec]
    cases T' with
    | recv peer' payload' next' =>
      have ih := LocalType.treeEq_toRec_iff_aux next next' (by cases hT; assumption)
        (by cases hT'; assumption)
      simp only [LocalType.toRec, LocalType.braceEq, Bool.and_eq_true, beq_iff_eq]
      constructor
      · intro h
        cases h with
        | act h => exact ⟨⟨rfl, rfl⟩, ih.1 h⟩
      · rintro ⟨⟨rfl, rfl⟩, h⟩
        exact .act (ih.2 h)
    | _ => exact ⟨fun h => (by cases h), fun h => (by simp [LocalType.braceEq] at h)⟩
  | .select peer branches, T', hT, hT' => by
    rw [RecType.treeEq_iff_head (LocalType.toRec_closed _) (LocalType.toRec_guarded _)
      (LocalType.toRec_closed T') (LocalType.toRec_guarded T'), LocalType.hnf_toRec,
      LocalType.hnf_toRec]
    cases T' with
    | select peer' branches' =>
      have hbs : branches.WellFormed := by cases hT; assumption
      have hbs' : branches'.WellFormed := by cases hT'; assumption
      have ihB := LocalType.Branches.treeEq_toRec_iff_aux branches hbs
      simp only [LocalType.toRec, LocalType.braceEq, Bool.and_eq_true, beq_iff_eq]
      rw [LocalType.Branches.braceEq_iff branches branches'
        (LocalType.Branches.labels_nodup_of_wellFormed _ hbs)
        (LocalType.Branches.labels_nodup_of_wellFormed _ hbs')]
      constructor
      · intro h
        cases h with
        | choice hlab hcont =>
          refine ⟨rfl, fun label => ?_, fun label x x' hx hx' => ?_⟩
          · rw [← LocalType.Branches.labels_toRec, ← LocalType.Branches.labels_toRec]
            exact hlab label
          · exact (ihB label x hx x' (LocalType.Branches.wellFormed_of_lookup _ _ _ hbs' hx')).1
              (hcont label _ _ (by rw [LocalType.Branches.lookup_toRec, hx]; rfl)
                (by rw [LocalType.Branches.lookup_toRec, hx']; rfl))
      · rintro ⟨rfl, hlab, hcont⟩
        refine .choice (fun label => ?_) (fun label y y' hy hy' => ?_)
        · rw [LocalType.Branches.labels_toRec, LocalType.Branches.labels_toRec]
          exact hlab label
        · rw [LocalType.Branches.lookup_toRec] at hy hy'
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
          obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 hy'
          exact (ihB label x hx x' (LocalType.Branches.wellFormed_of_lookup _ _ _ hbs' hx')).2
            (hcont label x x' hx hx')
    | _ => exact ⟨fun h => (by cases h), fun h => (by simp [LocalType.braceEq] at h)⟩
  | .branch peer branches, T', hT, hT' => by
    rw [RecType.treeEq_iff_head (LocalType.toRec_closed _) (LocalType.toRec_guarded _)
      (LocalType.toRec_closed T') (LocalType.toRec_guarded T'), LocalType.hnf_toRec,
      LocalType.hnf_toRec]
    cases T' with
    | branch peer' branches' =>
      have hbs : branches.WellFormed := by cases hT; assumption
      have hbs' : branches'.WellFormed := by cases hT'; assumption
      have ihB := LocalType.Branches.treeEq_toRec_iff_aux branches hbs
      simp only [LocalType.toRec, LocalType.braceEq, Bool.and_eq_true, beq_iff_eq]
      rw [LocalType.Branches.braceEq_iff branches branches'
        (LocalType.Branches.labels_nodup_of_wellFormed _ hbs)
        (LocalType.Branches.labels_nodup_of_wellFormed _ hbs')]
      constructor
      · intro h
        cases h with
        | choice hlab hcont =>
          refine ⟨rfl, fun label => ?_, fun label x x' hx hx' => ?_⟩
          · rw [← LocalType.Branches.labels_toRec, ← LocalType.Branches.labels_toRec]
            exact hlab label
          · exact (ihB label x hx x' (LocalType.Branches.wellFormed_of_lookup _ _ _ hbs' hx')).1
              (hcont label _ _ (by rw [LocalType.Branches.lookup_toRec, hx]; rfl)
                (by rw [LocalType.Branches.lookup_toRec, hx']; rfl))
      · rintro ⟨rfl, hlab, hcont⟩
        refine .choice (fun label => ?_) (fun label y y' hy hy' => ?_)
        · rw [LocalType.Branches.labels_toRec, LocalType.Branches.labels_toRec]
          exact hlab label
        · rw [LocalType.Branches.lookup_toRec] at hy hy'
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
          obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 hy'
          exact (ihB label x hx x' (LocalType.Branches.wellFormed_of_lookup _ _ _ hbs' hx')).2
            (hcont label x x' hx hx')
    | _ => exact ⟨fun h => (by cases h), fun h => (by simp [LocalType.braceEq] at h)⟩

/-- For every continuation of a well-formed finite branch list, regular-tree equality of
the embeddings is brace equality. -/
private theorem LocalType.Branches.treeEq_toRec_iff_aux {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] :
    ∀ (branches : LocalType.Branches P S L), branches.WellFormed →
      ∀ label next, branches.lookup label = some next → ∀ T', T'.WellFormed →
        (next.toRec.TreeEq T'.toRec ↔ next.braceEq T' = true)
  | .nil, _, _, _, h, _, _ => by simp [LocalType.Branches.lookup] at h
  | .cons entryLabel head tail, hw, label, next, h, T', hT' => by
    cases hw with
    | cons _ hh ht =>
      by_cases hl : label = entryLabel
      · simp only [LocalType.Branches.lookup, hl, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact LocalType.treeEq_toRec_iff_aux head T' hh hT'
      · simp only [LocalType.Branches.lookup, hl, ↓reduceIte] at h
        exact LocalType.Branches.treeEq_toRec_iff_aux tail ht label next h T' hT'
end

/-- On well-formed finite local types (distinct labels; empty lists allowed), regular-tree
equality of the embeddings is the brace equality of plain merging. -/
theorem LocalType.treeEq_toRec_iff_braceEq {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {T T' : LocalType P S L} (hT : T.WellFormed) (hT' : T'.WellFormed) :
    T.toRec.TreeEq T'.toRec ↔ T.braceEq T' = true := by
  exact LocalType.treeEq_toRec_iff_aux T T' hT hT'

end Cslib.SessionTypes
