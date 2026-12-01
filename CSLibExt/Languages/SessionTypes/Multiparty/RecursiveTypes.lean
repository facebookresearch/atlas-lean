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
  choice, and every label of a choice with its continuation. Read as branch-order-
  independent session-tree equality, this is for closed, guarded, label-valid terms; on raw
  syntax the observation relation uses the first matching branch for a repeated label, and
  free variables and unguarded binders such as `mu t. t` have no observation edges, so such
  stuck terms are all related to each other;
* finite binding graphs (`resolve`), and the decision procedure `treeEqB` for the stated
  observation relation `TreeEq` on closed guarded types; `treeEqB` is not a closedness,
  guardedness, or label-validity check;
* the embeddings `GlobalType.toRec` and `LocalType.toRec` of the finite types.

Guardedness is checked inside each variable's own binder: a prefix outside the binder does
not guard it, so `mu t. t`, `mu t. mu u. t` and `p -> q : U. mu t. t` are unguarded.
Equality is never decided by a fixed unfolding depth or by agreement on a bounded prefix.

Project-specific, not from the source: the de Bruijn representation, the observation
system, the graph decision procedure and the theorem statements. This module defines no
projection, transition system or process typing for recursive types; those for the finite
types are in `Multiparty.Projection`, `Multiparty.LTS` and `Multiparty.Typing`. No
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

mutual
/-- Entries of a recursive global branch list are nonempty exactly for `cons`. -/
private theorem RecGlobalType.Branches.labels_eq_nil_iff {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L), branches.labels = [] ↔ branches = .nil
  | .nil => by simp [RecGlobalType.Branches.labels, RecGlobalType.Branches.entries]
  | .cons _ _ _ => by simp [RecGlobalType.Branches.labels, RecGlobalType.Branches.entries]
end

/-- Labels of a `cons` branch list. -/
private theorem RecGlobalType.Branches.labels_cons {P S L : Type} (label : L)
    (head : RecGlobalType P S L) (tail : RecGlobalType.Branches P S L) :
    (RecGlobalType.Branches.cons label head tail).labels = label :: tail.labels := by
  simp [RecGlobalType.Branches.labels, RecGlobalType.Branches.entries]

mutual
/-- The Boolean checker decides label validity (term part of the mutual induction). -/
private theorem RecGlobalType.labelsCheck_iff_aux {P S L : Type} [DecidableEq L] :
    ∀ (G : RecGlobalType P S L), G.labelsCheck = true ↔ G.LabelsValid
  | .end => by simp [RecGlobalType.labelsCheck, RecGlobalType.LabelsValid.end]
  | .msg _ _ _ next => by
    rw [show (RecGlobalType.msg _ _ _ next).labelsCheck = next.labelsCheck from rfl,
      RecGlobalType.labelsCheck_iff_aux next]
    exact ⟨RecGlobalType.LabelsValid.msg, fun h => by cases h; assumption⟩
  | .choice _ _ branches => by
    have ih := RecGlobalType.Branches.labelsCheck_iff_aux branches
    have hnodup := RecGlobalType.Branches.labels_nodup_of_labelsValid branches
    simp only [RecGlobalType.labelsCheck, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨⟨hne, _⟩, hv⟩
      exact RecGlobalType.LabelsValid.choice
        (fun h => hne ((RecGlobalType.Branches.labels_eq_nil_iff branches).2 h)) hv
    · intro h
      cases h with
      | choice hne hv =>
        exact ⟨⟨fun h => hne ((RecGlobalType.Branches.labels_eq_nil_iff branches).1 h),
          hnodup hv⟩, hv⟩
  | .mu body => by
    rw [show (RecGlobalType.mu body).labelsCheck = body.labelsCheck from rfl,
      RecGlobalType.labelsCheck_iff_aux body]
    exact ⟨RecGlobalType.LabelsValid.mu, fun h => by cases h; assumption⟩
  | .var _ => by simp [RecGlobalType.labelsCheck, RecGlobalType.LabelsValid.var]

/-- The Boolean checker decides label validity (branch part of the mutual induction). -/
private theorem RecGlobalType.Branches.labelsCheck_iff_aux {P S L : Type} [DecidableEq L] :
    ∀ (branches : RecGlobalType.Branches P S L),
      branches.labelsCheck = true ↔ branches.LabelsValid
  | .nil => by simp [RecGlobalType.Branches.labelsCheck, RecGlobalType.Branches.LabelsValid.nil]
  | .cons label head tail => by
    have ih := RecGlobalType.labelsCheck_iff_aux head
    have ih' := RecGlobalType.Branches.labelsCheck_iff_aux tail
    simp only [RecGlobalType.Branches.labelsCheck, Bool.and_eq_true, decide_eq_true_eq, ih, ih']
    constructor
    · rintro ⟨⟨hl, hh⟩, ht⟩
      exact RecGlobalType.Branches.LabelsValid.cons hl hh ht
    · intro h
      cases h with
      | cons hl hh ht => exact ⟨⟨hl, hh⟩, ht⟩

/-- Label-valid branch lists have distinct labels. -/
private theorem RecGlobalType.Branches.labels_nodup_of_labelsValid {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L), branches.LabelsValid → branches.labels.Nodup
  | .nil, _ => by simp [RecGlobalType.Branches.labels, RecGlobalType.Branches.entries]
  | .cons label head tail, h => by
    cases h with
    | cons hl _ ht =>
      rw [RecGlobalType.Branches.labels_cons]
      exact List.nodup_cons.2 ⟨hl, RecGlobalType.Branches.labels_nodup_of_labelsValid tail ht⟩
end

/-- The Boolean checker decides label validity of recursive global types. -/
theorem RecGlobalType.labelsCheck_iff {P S L : Type} [DecidableEq L] (G : RecGlobalType P S L) :
    G.labelsCheck = true ↔ G.LabelsValid := by
  exact RecGlobalType.labelsCheck_iff_aux G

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

mutual
/-- Closedness is monotone in the number of enclosing binders. -/
private theorem RecGlobalType.closedAt_mono {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (m n : Nat), m ≤ n → G.closedAt m = true →
      G.closedAt n = true
  | .end, _, _, _, _ => rfl
  | .msg _ _ _ next, m, n, h, hc => RecGlobalType.closedAt_mono next m n h hc
  | .choice _ _ branches, m, n, h, hc => RecGlobalType.Branches.closedAt_mono branches m n h hc
  | .mu body, m, n, h, hc => RecGlobalType.closedAt_mono body (m + 1) (n + 1) (by omega) hc
  | .var _, _, _, h, hc => by
    simp only [RecGlobalType.closedAt, decide_eq_true_eq] at hc ⊢
    omega

/-- Closedness of branch lists is monotone in the number of enclosing binders. -/
private theorem RecGlobalType.Branches.closedAt_mono {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L) (m n : Nat), m ≤ n →
      branches.closedAt m = true → branches.closedAt n = true
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, m, n, h, hc => by
    simp only [RecGlobalType.Branches.closedAt, Bool.and_eq_true] at hc ⊢
    exact ⟨RecGlobalType.closedAt_mono head m n h hc.1,
      RecGlobalType.Branches.closedAt_mono tail m n h hc.2⟩
end

mutual
/-- Shifting does not change a type closed under at most `cutoff` binders. -/
private theorem RecGlobalType.liftAt_of_closedAt {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (bound cutoff : Nat), bound ≤ cutoff →
      G.closedAt bound = true → G.liftAt cutoff = G
  | .end, _, _, _, _ => rfl
  | .msg _ _ _ next, bound, cutoff, h, hc => by
    rw [show (RecGlobalType.msg _ _ _ next).liftAt cutoff = .msg _ _ _ (next.liftAt cutoff)
      from rfl, RecGlobalType.liftAt_of_closedAt next bound cutoff h hc]
  | .choice _ _ branches, bound, cutoff, h, hc => by
    rw [show (RecGlobalType.choice _ _ branches).liftAt cutoff =
      .choice _ _ (branches.liftAt cutoff) from rfl,
      RecGlobalType.Branches.liftAt_of_closedAt branches bound cutoff h hc]
  | .mu body, bound, cutoff, h, hc => by
    rw [show (RecGlobalType.mu body).liftAt cutoff = .mu (body.liftAt (cutoff + 1)) from rfl,
      RecGlobalType.liftAt_of_closedAt body (bound + 1) (cutoff + 1) (by omega) hc]
  | .var index, bound, cutoff, h, hc => by
    simp only [RecGlobalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecGlobalType.liftAt]
    have h1 : ¬ cutoff ≤ index := by omega
    simp only [h1, ↓reduceIte]

/-- Shifting does not change a branch list closed under at most `cutoff` binders. -/
private theorem RecGlobalType.Branches.liftAt_of_closedAt {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L) (bound cutoff : Nat), bound ≤ cutoff →
      branches.closedAt bound = true → branches.liftAt cutoff = branches
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, bound, cutoff, h, hc => by
    simp only [RecGlobalType.Branches.closedAt, Bool.and_eq_true] at hc
    rw [show (RecGlobalType.Branches.cons _ head tail).liftAt cutoff =
      .cons _ (head.liftAt cutoff) (tail.liftAt cutoff) from rfl,
      RecGlobalType.liftAt_of_closedAt head bound cutoff h hc.1,
      RecGlobalType.Branches.liftAt_of_closedAt tail bound cutoff h hc.2]
end

mutual
/-- Substituting a closed type for index `index` leaves `index` binders to close. -/
private theorem RecGlobalType.closedAt_substAt {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (index : Nat) (value : RecGlobalType P S L),
      G.closedAt (index + 1) = true → value.closedAt 0 = true →
        (G.substAt index value).closedAt index = true
  | .end, _, _, _, _ => rfl
  | .msg _ _ _ next, index, value, hc, hv =>
    RecGlobalType.closedAt_substAt next index value hc hv
  | .choice _ _ branches, index, value, hc, hv =>
    RecGlobalType.Branches.closedAt_substAt branches index value hc hv
  | .mu body, index, value, hc, hv => by
    change (body.substAt (index + 1) (value.liftAt 0)).closedAt (index + 1) = true
    rw [RecGlobalType.liftAt_of_closedAt value 0 0 le_rfl hv]
    exact RecGlobalType.closedAt_substAt body (index + 1) value hc hv
  | .var other, index, value, hc, hv => by
    simp only [RecGlobalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecGlobalType.substAt]
    by_cases h1 : other < index
    · simp only [h1, ↓reduceIte]
      simpa [RecGlobalType.closedAt] using h1
    · have h2 : other = index := by omega
      subst h2
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact RecGlobalType.closedAt_mono value 0 other (Nat.zero_le _) hv

/-- Substitution of a closed type in a branch list. -/
private theorem RecGlobalType.Branches.closedAt_substAt {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L) (index : Nat) (value : RecGlobalType P S L),
      branches.closedAt (index + 1) = true → value.closedAt 0 = true →
        (branches.substAt index value).closedAt index = true
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, index, value, hc, hv => by
    simp only [RecGlobalType.Branches.closedAt, Bool.and_eq_true] at hc
    change (head.substAt index value).closedAt index &&
      (tail.substAt index value).closedAt index = true
    rw [RecGlobalType.closedAt_substAt head index value hc.1 hv,
      RecGlobalType.Branches.closedAt_substAt tail index value hc.2 hv]
    rfl
end

/-- Unfolding preserves closedness. -/
theorem RecGlobalType.closed_unfold {P S L : Type} {G : RecGlobalType P S L} (hc : G.Closed) :
    G.unfold.Closed := by
  cases G with
  | mu body => exact RecGlobalType.closedAt_substAt body 0 (.mu body) hc hc
  | _ => exact hc

mutual
/-- Guardedness is antitone in the number of binders entered since the last prefix. -/
private theorem RecGlobalType.guardedAt_mono {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (m n : Nat), m ≤ n → G.guardedAt n = true →
      G.guardedAt m = true
  | .end, _, _, _, _ => rfl
  | .msg _ _ _ _, _, _, _, hg => hg
  | .choice _ _ _, _, _, _, hg => hg
  | .mu body, m, n, h, hg => RecGlobalType.guardedAt_mono body (m + 1) (n + 1) (by omega) hg
  | .var _, _, _, h, hg => by
    simp only [RecGlobalType.guardedAt, decide_eq_true_eq] at hg ⊢
    omega
end

/-- A type closed and guarded under `bound` binders is guarded at every count: no variable
occurs before its first action prefix. -/
private theorem RecGlobalType.guardedAt_of_closedAt {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (bound : Nat), G.closedAt bound = true →
      G.guardedAt bound = true → ∀ entered, G.guardedAt entered = true
  | .end, _, _, _, _ => rfl
  | .msg _ _ _ _, _, _, hg, _ => hg
  | .choice _ _ _, _, _, hg, _ => hg
  | .mu body, bound, hc, hg, entered =>
    RecGlobalType.guardedAt_of_closedAt body (bound + 1) hc hg (entered + 1)
  | .var _, _, hc, hg, _ => by
    simp only [RecGlobalType.closedAt, RecGlobalType.guardedAt, decide_eq_true_eq] at hc hg
    omega

mutual
/-- Substituting a closed type guarded at every count preserves guardedness. -/
private theorem RecGlobalType.guardedAt_substAt {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (index entered : Nat) (value : RecGlobalType P S L),
      G.guardedAt entered = true → G.closedAt (index + 1) = true → value.closedAt 0 = true →
        (∀ m, value.guardedAt m = true) → (G.substAt index value).guardedAt entered = true
  | .end, _, _, _, _, _, _, _ => rfl
  | .msg _ _ _ next, index, _, value, hg, hc, hv, hvg =>
    RecGlobalType.guardedAt_substAt next index 0 value hg hc hv hvg
  | .choice _ _ branches, index, _, value, hg, hc, hv, hvg =>
    RecGlobalType.Branches.guardedAt_substAt branches index value hg hc hv hvg
  | .mu body, index, entered, value, hg, hc, hv, hvg => by
    change (body.substAt (index + 1) (value.liftAt 0)).guardedAt (entered + 1) = true
    rw [RecGlobalType.liftAt_of_closedAt value 0 0 le_rfl hv]
    exact RecGlobalType.guardedAt_substAt body (index + 1) (entered + 1) value hg hc hv hvg
  | .var other, index, entered, value, hg, hc, _, hvg => by
    simp only [RecGlobalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecGlobalType.substAt]
    by_cases h1 : other < index
    · simp only [h1, ↓reduceIte]
      exact hg
    · have h2 : other = index := by omega
      subst h2
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact hvg entered

/-- Substitution in a branch list preserves guardedness. -/
private theorem RecGlobalType.Branches.guardedAt_substAt {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L) (index : Nat) (value : RecGlobalType P S L),
      branches.guardedAt = true → branches.closedAt (index + 1) = true →
        value.closedAt 0 = true → (∀ m, value.guardedAt m = true) →
          (branches.substAt index value).guardedAt = true
  | .nil, _, _, _, _, _, _ => rfl
  | .cons _ head tail, index, value, hg, hc, hv, hvg => by
    simp only [RecGlobalType.Branches.guardedAt, RecGlobalType.Branches.closedAt,
      Bool.and_eq_true] at hg hc
    change (head.substAt index value).guardedAt 0 && (tail.substAt index value).guardedAt = true
    rw [RecGlobalType.guardedAt_substAt head index 0 value hg.1 hc.1 hv hvg,
      RecGlobalType.Branches.guardedAt_substAt tail index value hg.2 hc.2 hv hvg]
    rfl
end

/-- Unfolding a closed guarded type preserves guardedness. -/
theorem RecGlobalType.guarded_unfold {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) : G.unfold.Guarded := by
  cases G with
  | mu body =>
    exact RecGlobalType.guardedAt_substAt body 0 0 (.mu body)
      (RecGlobalType.guardedAt_mono body 0 1 (Nat.zero_le _) hg) hc hc
      (RecGlobalType.guardedAt_of_closedAt (.mu body) 0 hc hg)
  | _ => exact hg

mutual
/-- Shifting does not change labels. -/
private theorem RecGlobalType.Branches.labels_liftAt {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L) (cutoff : Nat),
      (branches.liftAt cutoff).labels = branches.labels
  | .nil, _ => rfl
  | .cons label _ tail, cutoff => by
    change (RecGlobalType.Branches.cons label _ (tail.liftAt cutoff)).labels = _
    rw [RecGlobalType.Branches.labels_cons, RecGlobalType.Branches.labels_cons,
      RecGlobalType.Branches.labels_liftAt tail cutoff]
end

mutual
/-- Substitution does not change labels. -/
private theorem RecGlobalType.Branches.labels_substAt {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L) (index : Nat) (value : RecGlobalType P S L),
      (branches.substAt index value).labels = branches.labels
  | .nil, _, _ => rfl
  | .cons label _ tail, index, value => by
    change (RecGlobalType.Branches.cons label _ (tail.substAt index value)).labels = _
    rw [RecGlobalType.Branches.labels_cons, RecGlobalType.Branches.labels_cons,
      RecGlobalType.Branches.labels_substAt tail index value]
end

mutual
/-- Shifting preserves label validity. -/
private theorem RecGlobalType.labelsValid_liftAt {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (cutoff : Nat), G.LabelsValid → (G.liftAt cutoff).LabelsValid
  | .end, _, h => h
  | .msg _ _ _ next, cutoff, h => by
    cases h with
    | msg h => exact RecGlobalType.LabelsValid.msg (RecGlobalType.labelsValid_liftAt next cutoff h)
  | .choice _ _ branches, cutoff, h => by
    cases h with
    | choice hne h =>
      refine RecGlobalType.LabelsValid.choice ?_
        (RecGlobalType.Branches.labelsValid_liftAt branches cutoff h)
      cases branches with
      | nil => exact absurd rfl hne
      | cons _ _ _ => exact fun h => by simp [RecGlobalType.Branches.liftAt] at h
  | .mu body, cutoff, h => by
    cases h with
    | mu h => exact RecGlobalType.LabelsValid.mu (RecGlobalType.labelsValid_liftAt body _ h)
  | .var index, cutoff, _ => by
    simp only [RecGlobalType.liftAt]
    split <;> exact RecGlobalType.LabelsValid.var

/-- Shifting preserves label validity of branch lists. -/
private theorem RecGlobalType.Branches.labelsValid_liftAt {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L) (cutoff : Nat),
      branches.LabelsValid → (branches.liftAt cutoff).LabelsValid
  | .nil, _, h => h
  | .cons _ head tail, cutoff, h => by
    cases h with
    | cons hl hh ht =>
      exact RecGlobalType.Branches.LabelsValid.cons
        (by rw [RecGlobalType.Branches.labels_liftAt]; exact hl)
        (RecGlobalType.labelsValid_liftAt head cutoff hh)
        (RecGlobalType.Branches.labelsValid_liftAt tail cutoff ht)
end

mutual
/-- Substituting a label-valid type preserves label validity. -/
private theorem RecGlobalType.labelsValid_substAt {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (index : Nat) (value : RecGlobalType P S L),
      G.LabelsValid → value.LabelsValid → (G.substAt index value).LabelsValid
  | .end, _, _, h, _ => h
  | .msg _ _ _ next, index, value, h, hv => by
    cases h with
    | msg h =>
      exact RecGlobalType.LabelsValid.msg (RecGlobalType.labelsValid_substAt next index value h hv)
  | .choice _ _ branches, index, value, h, hv => by
    cases h with
    | choice hne h =>
      refine RecGlobalType.LabelsValid.choice ?_
        (RecGlobalType.Branches.labelsValid_substAt branches index value h hv)
      cases branches with
      | nil => exact absurd rfl hne
      | cons _ _ _ => exact fun h => by simp [RecGlobalType.Branches.substAt] at h
  | .mu body, index, value, h, hv => by
    cases h with
    | mu h =>
      exact RecGlobalType.LabelsValid.mu (RecGlobalType.labelsValid_substAt body (index + 1)
        (value.liftAt 0) h (RecGlobalType.labelsValid_liftAt value 0 hv))
  | .var other, index, value, _, hv => by
    simp only [RecGlobalType.substAt]
    split
    · exact RecGlobalType.LabelsValid.var
    · split
      · exact hv
      · exact RecGlobalType.LabelsValid.var

/-- Substitution in a branch list preserves label validity. -/
private theorem RecGlobalType.Branches.labelsValid_substAt {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L) (index : Nat) (value : RecGlobalType P S L),
      branches.LabelsValid → value.LabelsValid → (branches.substAt index value).LabelsValid
  | .nil, _, _, h, _ => h
  | .cons _ head tail, index, value, h, hv => by
    cases h with
    | cons hl hh ht =>
      exact RecGlobalType.Branches.LabelsValid.cons
        (by rw [RecGlobalType.Branches.labels_substAt]; exact hl)
        (RecGlobalType.labelsValid_substAt head index value hh hv)
        (RecGlobalType.Branches.labelsValid_substAt tail index value ht hv)
end

/-- Unfolding preserves label validity. -/
theorem RecGlobalType.labelsValid_unfold {P S L : Type} {G : RecGlobalType P S L}
    (hl : G.LabelsValid) : G.unfold.LabelsValid := by
  cases G with
  | mu body =>
    cases hl with
    | mu h => exact RecGlobalType.labelsValid_substAt body 0 (.mu body) h (.mu h)
  | _ => exact hl

/-- The head normal form of a closed type is closed. -/
theorem RecGlobalType.closed_hnf {P S L : Type} {G : RecGlobalType P S L} (hc : G.Closed) :
    G.hnf.Closed := by
  unfold RecGlobalType.hnf
  generalize G.leadingMus = n
  induction n generalizing G with
  | zero => exact hc
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (RecGlobalType.closed_unfold hc)

/-- The head normal form of a closed guarded type is guarded. -/
theorem RecGlobalType.guarded_hnf {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) : G.hnf.Guarded := by
  unfold RecGlobalType.hnf
  generalize G.leadingMus = n
  induction n generalizing G with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (RecGlobalType.closed_unfold hc) (RecGlobalType.guarded_unfold hc hg)

/-- The leading binder chain of a type does not end in a variable. -/
private def RecGlobalType.HeadOk {P S L : Type} : RecGlobalType P S L → Prop
  | .mu body => body.HeadOk
  | .var _ => False
  | _ => True

/-- A type closed and guarded under `bound` binders has no variable at the end of its leading
binder chain. -/
private theorem RecGlobalType.headOk_of_closedAt {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (bound : Nat), G.closedAt bound = true →
      G.guardedAt bound = true → G.HeadOk
  | .end, _, _, _ => trivial
  | .msg _ _ _ _, _, _, _ => trivial
  | .choice _ _ _, _, _, _ => trivial
  | .mu body, bound, hc, hg => RecGlobalType.headOk_of_closedAt body (bound + 1) hc hg
  | .var _, _, hc, hg => by
    simp only [RecGlobalType.closedAt, RecGlobalType.guardedAt, decide_eq_true_eq] at hc hg
    omega

/-- Substitution keeps the leading binder chain and its non-variable end. -/
private theorem RecGlobalType.headOk_substAt {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (index : Nat) (value : RecGlobalType P S L), G.HeadOk →
      (G.substAt index value).HeadOk ∧ (G.substAt index value).leadingMus = G.leadingMus
  | .end, _, _, _ => ⟨trivial, rfl⟩
  | .msg _ _ _ _, _, _, _ => ⟨trivial, rfl⟩
  | .choice _ _ _, _, _, _ => ⟨trivial, rfl⟩
  | .mu body, index, value, h => by
    obtain ⟨h1, h2⟩ := RecGlobalType.headOk_substAt body (index + 1) (value.liftAt 0) h
    exact ⟨h1, by
      change (body.substAt (index + 1) (value.liftAt 0)).leadingMus + 1 = body.leadingMus + 1
      rw [h2]⟩
  | .var _, _, _, h => h.elim

/-- Unfolding along the leading binder chain reaches a head with no leading binder. -/
private theorem RecGlobalType.headOk_iterate {P S L : Type} :
    ∀ (n : Nat) (G : RecGlobalType P S L), G.HeadOk → G.leadingMus = n →
      (RecGlobalType.unfold^[n] G).HeadOk ∧ (RecGlobalType.unfold^[n] G).leadingMus = 0
  | 0, _, h, hn => ⟨h, hn⟩
  | n + 1, G, h, hn => by
    cases G with
    | mu body =>
      rw [Function.iterate_succ_apply]
      obtain ⟨h1, h2⟩ := RecGlobalType.headOk_substAt body 0 (.mu body) h
      have h1' : (RecGlobalType.mu body).unfold.HeadOk := h1
      have h2' : (RecGlobalType.mu body).unfold.leadingMus = body.leadingMus := h2
      exact RecGlobalType.headOk_iterate n _ h1' (by
        rw [h2']
        simpa [RecGlobalType.leadingMus] using hn)
    | _ => simp [RecGlobalType.leadingMus] at hn

/-- The head normal form of a closed guarded type has no variable or leading binder. -/
private theorem RecGlobalType.hnf_headOk {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) : G.hnf.HeadOk ∧ G.hnf.leadingMus = 0 :=
  RecGlobalType.headOk_iterate _ G (RecGlobalType.headOk_of_closedAt G 0 hc hg) rfl

/-- The head normal form of a closed guarded type is not a binder. -/
theorem RecGlobalType.hnf_ne_mu {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) (body : RecGlobalType P S L) : G.hnf ≠ .mu body := by
  intro h
  have := (RecGlobalType.hnf_headOk hc hg).2
  rw [h] at this
  simp [RecGlobalType.leadingMus] at this

/-- The head normal form of a closed guarded type is not a variable. -/
theorem RecGlobalType.hnf_ne_var {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) (index : Nat) : G.hnf ≠ .var index := by
  intro h
  have := (RecGlobalType.hnf_headOk hc hg).1
  rw [h] at this
  exact this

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

/-- Strong bisimilarity of the observation system `obsLTS` on recursive global types. On
closed, guarded, label-valid types this is equality of the regular trees they denote, with
choices compared as label-indexed families (`treeEq_iff_head`). On other terms it is only
this observation relation: a repeated label is observed at its first entry, and free
variables and unguarded binders such as `mu t. t` have no observations, so they are all
related to each other. It is not equality of presentations and not agreement on a bounded
prefix. -/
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

/-- A label found by `lookup` is among the labels. -/
private theorem RecGlobalType.Branches.mem_labels_of_lookup {P S L : Type} [DecidableEq L] :
    ∀ (branches : RecGlobalType.Branches P S L) (label : L) (next : RecGlobalType P S L),
      branches.lookup label = some next → label ∈ branches.labels
  | .nil, _, _, h => by simp [RecGlobalType.Branches.lookup] at h
  | .cons entryLabel _ tail, label, next, h => by
    rw [RecGlobalType.Branches.labels_cons]
    by_cases hl : label = entryLabel
    · exact List.mem_cons.2 (Or.inl hl)
    · have h' : tail.lookup label = some next := by
        simpa [RecGlobalType.Branches.lookup, hl] using h
      exact List.mem_cons.2
        (Or.inr (RecGlobalType.Branches.mem_labels_of_lookup tail label next h'))

/-- Every label has a continuation found by `lookup`. -/
private theorem RecGlobalType.Branches.lookup_of_mem_labels {P S L : Type} [DecidableEq L] :
    ∀ (branches : RecGlobalType.Branches P S L) (label : L), label ∈ branches.labels →
      ∃ next, branches.lookup label = some next
  | .nil, _, h => by simp [RecGlobalType.Branches.labels, RecGlobalType.Branches.entries] at h
  | .cons entryLabel head tail, label, h => by
    rw [RecGlobalType.Branches.labels_cons] at h
    by_cases hl : label = entryLabel
    · exact ⟨head, by simp [RecGlobalType.Branches.lookup, hl]⟩
    · obtain ⟨next, hn⟩ := RecGlobalType.Branches.lookup_of_mem_labels tail label
        ((List.mem_cons.1 h).resolve_left hl)
      exact ⟨next, by simpa [RecGlobalType.Branches.lookup, hl] using hn⟩

/-- Head correspondence is monotone in the relation on continuations. -/
private theorem RecGlobalType.HeadMatch.mono {P S L : Type} [DecidableEq L]
    {R R' : RecGlobalType P S L → RecGlobalType P S L → Prop} (hRR : ∀ G G', R G G' → R' G G')
    {G G' : RecGlobalType P S L} (h : RecGlobalType.HeadMatch R G G') :
    RecGlobalType.HeadMatch R' G G' := by
  cases h with
  | done => exact .done
  | msg h => exact .msg (hRR _ _ h)
  | choice hl hc =>
    exact .choice hl fun label next next' h1 h2 => hRR _ _ (hc label next next' h1 h2)

/-- Head correspondence for the converse relation. -/
private theorem RecGlobalType.HeadMatch.flip {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecGlobalType P S L → Prop} {G G' : RecGlobalType P S L}
    (h : RecGlobalType.HeadMatch R G G') : RecGlobalType.HeadMatch (fun a b => R b a) G' G := by
  cases h with
  | done => exact .done
  | msg h => exact .msg h
  | choice hl hc =>
    exact .choice (fun label => (hl label).symm)
      fun label next next' h1 h2 => hc label next' next h2 h1

/-- Matching heads let every observation of the first type be answered by the second. -/
private theorem RecGlobalType.headMatch_forward {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecGlobalType P S L → Prop} {G G' : RecGlobalType P S L}
    (hr : R G G') (hm : RecGlobalType.HeadMatch R G.hnf G'.hnf) :
    ∀ obs G₁, RecGlobalType.ObsEdge G obs G₁ →
      ∃ G₂, RecGlobalType.ObsEdge G' obs G₂ ∧ R G₁ G₂ := by
  intro obs G₁ htr
  cases htr with
  | done h1 =>
    rw [h1] at hm
    generalize h2 : G'.hnf = x at hm
    cases hm with
    | done => exact ⟨G', .done h2, hr⟩
  | msg h1 =>
    rw [h1] at hm
    generalize h2 : G'.hnf = x at hm
    cases hm with
    | msg h => exact ⟨_, .msg h2, h⟩
  | choiceHead h1 =>
    rw [h1] at hm
    generalize h2 : G'.hnf = x at hm
    cases hm with
    | choice _ _ => exact ⟨G', .choiceHead h2, hr⟩
  | choice h1 hl =>
    rw [h1] at hm
    generalize h2 : G'.hnf = x at hm
    cases hm with
    | choice hlab hcont =>
      obtain ⟨next', hn⟩ := RecGlobalType.Branches.lookup_of_mem_labels _ _
        ((hlab _).1 (RecGlobalType.Branches.mem_labels_of_lookup _ _ _ hl))
      exact ⟨next', .choice h2 hn, hcont _ _ _ hl hn⟩

/-- A relation whose pairs have matching heads is a bisimulation of the observation system. -/
private theorem RecGlobalType.isBisimulation_of_headMatch {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecGlobalType P S L → Prop}
    (hR : ∀ G G', R G G' → RecGlobalType.HeadMatch R G.hnf G'.hnf) :
    _root_.Cslib.LTS.IsBisimulation RecGlobalType.obsLTS RecGlobalType.obsLTS R := by
  intro G G' hr obs
  exact ⟨RecGlobalType.headMatch_forward hr (hR G G' hr) obs,
    fun G₂ htr => by
      obtain ⟨G₁, h1, h2⟩ := RecGlobalType.headMatch_forward (R := fun a b => R b a) hr
        (RecGlobalType.HeadMatch.flip (hR G G' hr)) obs G₂ htr
      exact ⟨G₁, h1, h2⟩⟩

/-- Types with the same head normal form are tree-equal. -/
private theorem RecGlobalType.treeEq_of_hnf_eq {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} (h : G.hnf = G'.hnf) : G.TreeEq G' := by
  refine ⟨fun a b => a.hnf = b.hnf, h, ?_⟩
  have fwd : ∀ (a b : RecGlobalType P S L), a.hnf = b.hnf → ∀ obs a',
      RecGlobalType.ObsEdge a obs a' →
        ∃ b', RecGlobalType.ObsEdge b obs b' ∧ a'.hnf = b'.hnf := by
    intro a b hab obs a' htr
    cases htr with
    | done h1 => exact ⟨b, .done (hab ▸ h1), hab⟩
    | msg h1 => exact ⟨a', .msg (hab ▸ h1), rfl⟩
    | choiceHead h1 => exact ⟨b, .choiceHead (hab ▸ h1), hab⟩
    | choice h1 hl => exact ⟨a', .choice (hab ▸ h1) hl, rfl⟩
  intro a b hab obs
  exact ⟨fwd a b hab obs, fun b' htr => by
    obtain ⟨a', h1, h2⟩ := fwd b a hab.symm obs b' htr
    exact ⟨a', h1, h2.symm⟩⟩

/-- The head normal form of a closed guarded type is a completion, a message or a choice. -/
private theorem RecGlobalType.hnf_cases {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) :
    G.hnf = .end ∨ (∃ sender receiver payload next, G.hnf = .msg sender receiver payload next) ∨
      ∃ sender receiver branches, G.hnf = .choice sender receiver branches := by
  have h1 := RecGlobalType.hnf_ne_mu hc hg
  have h2 := RecGlobalType.hnf_ne_var hc hg
  generalize G.hnf = x at h1 h2 ⊢
  cases x with
  | «end» => exact Or.inl rfl
  | msg s r u n => exact Or.inr (Or.inl ⟨s, r, u, n, rfl⟩)
  | choice s r b => exact Or.inr (Or.inr ⟨s, r, b, rfl⟩)
  | mu body => exact absurd rfl (h1 body)
  | var i => exact absurd rfl (h2 i)

/-- Regular-tree equality is reflexive. -/
theorem RecGlobalType.TreeEq.refl {P S L : Type} [DecidableEq L] (G : RecGlobalType P S L) :
    G.TreeEq G := by
  exact _root_.Cslib.LTS.HomBisimilarity.refl G

/-- Regular-tree equality is symmetric. -/
theorem RecGlobalType.TreeEq.symm {P S L : Type} [DecidableEq L] {G G' : RecGlobalType P S L}
    (h : G.TreeEq G') : G'.TreeEq G := by
  exact _root_.Cslib.LTS.Bisimilarity.symm h

/-- Regular-tree equality is transitive. -/
theorem RecGlobalType.TreeEq.trans {P S L : Type} [DecidableEq L]
    {G G' G'' : RecGlobalType P S L} (h : G.TreeEq G') (h' : G'.TreeEq G'') :
    G.TreeEq G'' := by
  exact _root_.Cslib.LTS.Bisimilarity.trans h h'

/-- Regular-tree equality is an equivalence relation. -/
theorem RecGlobalType.treeEq_equivalence {P S L : Type} [DecidableEq L] :
    Equivalence (RecGlobalType.TreeEq (P := P) (S := S) (L := L)) := by
  exact ⟨RecGlobalType.TreeEq.refl, RecGlobalType.TreeEq.symm, RecGlobalType.TreeEq.trans⟩

/-- Coinduction: a relation whose related types have matching head normal forms is contained
in regular-tree equality. -/
theorem RecGlobalType.TreeEq.coind {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecGlobalType P S L → Prop}
    (hR : ∀ G G', R G G' → RecGlobalType.HeadMatch R G.hnf G'.hnf)
    {G G' : RecGlobalType P S L} (h : R G G') : G.TreeEq G' := by
  exact ⟨R, h, RecGlobalType.isBisimulation_of_headMatch hR⟩

/-- On closed guarded types, regular-tree equality is exactly head correspondence with
tree-equal continuations. -/
theorem RecGlobalType.treeEq_iff_head {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded) (hc' : G'.Closed)
    (hg' : G'.Guarded) :
    G.TreeEq G' ↔ RecGlobalType.HeadMatch RecGlobalType.TreeEq G.hnf G'.hnf := by
  constructor
  · intro h
    have fwd : ∀ obs G₁, RecGlobalType.ObsEdge G obs G₁ →
        ∃ G₂, RecGlobalType.ObsEdge G' obs G₂ ∧ G₁.TreeEq G₂ :=
      fun obs G₁ htr => _root_.Cslib.LTS.Bisimilarity.follow_fst h htr
    have bwd : ∀ obs G₂, RecGlobalType.ObsEdge G' obs G₂ →
        ∃ G₁, RecGlobalType.ObsEdge G obs G₁ ∧ G₁.TreeEq G₂ :=
      fun obs G₂ htr => _root_.Cslib.LTS.Bisimilarity.follow_snd h htr
    rcases RecGlobalType.hnf_cases hc hg with hG | ⟨s, r, u, n, hG⟩ | ⟨s, r, b, hG⟩ <;>
      rcases RecGlobalType.hnf_cases hc' hg' with hG' | ⟨s', r', u', n', hG'⟩ | ⟨s', r', b', hG'⟩
    · rw [hG, hG']
      exact .done
    · obtain ⟨_, htr, _⟩ := fwd _ _ (.done hG)
      cases htr with
      | done h2 => rw [hG'] at h2; cases h2
    · obtain ⟨_, htr, _⟩ := fwd _ _ (.done hG)
      cases htr with
      | done h2 => rw [hG'] at h2; cases h2
    · obtain ⟨_, htr, _⟩ := fwd _ _ (.msg hG)
      cases htr with
      | msg h2 => rw [hG'] at h2; cases h2
    · obtain ⟨n₂, htr, hn⟩ := fwd _ _ (.msg hG)
      cases htr with
      | msg h2 =>
        rw [hG'] at h2
        simp only [RecGlobalType.msg.injEq] at h2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
        rw [hG, hG']
        exact .msg hn
    · obtain ⟨_, htr, _⟩ := fwd _ _ (.msg hG)
      cases htr with
      | msg h2 => rw [hG'] at h2; cases h2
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
        simp only [RecGlobalType.choice.injEq] at h2
        obtain ⟨rfl, rfl, -⟩ := h2
        rw [hG, hG']
        refine .choice (fun label => ⟨fun hl => ?_, fun hl => ?_⟩) fun label next next' h1 h2 => ?_
        · obtain ⟨next, hn⟩ := RecGlobalType.Branches.lookup_of_mem_labels _ _ hl
          obtain ⟨_, htr, _⟩ := fwd _ _ (.choice hG hn)
          cases htr with
          | choice h3 h4 =>
            rw [hG'] at h3
            simp only [RecGlobalType.choice.injEq] at h3
            obtain ⟨-, -, rfl⟩ := h3
            exact RecGlobalType.Branches.mem_labels_of_lookup _ _ _ h4
        · obtain ⟨next', hn⟩ := RecGlobalType.Branches.lookup_of_mem_labels _ _ hl
          obtain ⟨_, htr, _⟩ := bwd _ _ (.choice hG' hn)
          cases htr with
          | choice h3 h4 =>
            rw [hG] at h3
            simp only [RecGlobalType.choice.injEq] at h3
            obtain ⟨-, -, rfl⟩ := h3
            exact RecGlobalType.Branches.mem_labels_of_lookup _ _ _ h4
        · obtain ⟨_, htr, hn⟩ := fwd _ _ (.choice hG h1)
          cases htr with
          | choice h3 h4 =>
            rw [hG'] at h3
            simp only [RecGlobalType.choice.injEq] at h3
            obtain ⟨-, -, rfl⟩ := h3
            rw [h2] at h4
            cases h4
            exact hn
  · intro hm
    refine ⟨fun a b => (a = G ∧ b = G') ∨ a.TreeEq b, Or.inl ⟨rfl, rfl⟩, ?_⟩
    have hm' : RecGlobalType.HeadMatch (fun a b => (a = G ∧ b = G') ∨ a.TreeEq b) G.hnf G'.hnf :=
      RecGlobalType.HeadMatch.mono (fun _ _ h => Or.inr h) hm
    intro a b hab obs
    rcases hab with ⟨rfl, rfl⟩ | hab
    · exact ⟨RecGlobalType.headMatch_forward (Or.inl ⟨rfl, rfl⟩) hm' obs, fun b' htr => by
        obtain ⟨a', h1, h2⟩ := RecGlobalType.headMatch_forward
          (R := fun x y => (y = a ∧ x = b) ∨ y.TreeEq x) (Or.inl ⟨rfl, rfl⟩)
          (RecGlobalType.HeadMatch.flip hm') obs b' htr
        exact ⟨a', h1, h2⟩⟩
    · exact ⟨fun a' htr => by
        obtain ⟨b', h1, h2⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hab htr
        exact ⟨b', h1, Or.inr h2⟩, fun b' htr => by
        obtain ⟨a', h1, h2⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd hab htr
        exact ⟨a', h1, Or.inr h2⟩⟩

/-- Folding and unfolding denote the same tree. -/
theorem RecGlobalType.treeEq_unfold {P S L : Type} [DecidableEq L] {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) : G.TreeEq G.unfold := by
  cases G with
  | mu body =>
    apply RecGlobalType.treeEq_of_hnf_eq
    obtain ⟨-, h2⟩ := RecGlobalType.headOk_substAt body 0 (.mu body)
      (RecGlobalType.headOk_of_closedAt (.mu body) 0 hc hg)
    have h2' : (RecGlobalType.mu body).unfold.leadingMus = body.leadingMus := h2
    unfold RecGlobalType.hnf
    rw [h2']
    exact Function.iterate_succ_apply _ _ _
  | _ => exact RecGlobalType.TreeEq.refl _

/-- A closed guarded type and its head normal form denote the same tree. -/
theorem RecGlobalType.treeEq_hnf {P S L : Type} [DecidableEq L] {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) : G.TreeEq G.hnf := by
  apply RecGlobalType.treeEq_of_hnf_eq
  change G.hnf = RecGlobalType.unfold^[G.hnf.leadingMus] G.hnf
  rw [(RecGlobalType.hnf_headOk hc hg).2]
  rfl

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

mutual
/-- Simultaneous substitution of closed types for the free indices (index `depth + j` becomes
`env[j]`); bound indices below `depth` are kept. -/
private def RecGlobalType.substEnv {P S L : Type} :
    Nat → List (RecGlobalType P S L) → RecGlobalType P S L → RecGlobalType P S L
  | _, _, .end => .end
  | depth, env, .msg sender receiver payload next =>
    .msg sender receiver payload (RecGlobalType.substEnv depth env next)
  | depth, env, .choice sender receiver branches =>
    .choice sender receiver (RecGlobalType.Branches.substEnv depth env branches)
  | depth, env, .mu body => .mu (RecGlobalType.substEnv (depth + 1) env body)
  | depth, env, .var index =>
    if index < depth then .var index else env.getD (index - depth) (.var index)

/-- Simultaneous substitution in every continuation of a branch list. -/
private def RecGlobalType.Branches.substEnv {P S L : Type} :
    Nat → List (RecGlobalType P S L) → RecGlobalType.Branches P S L →
      RecGlobalType.Branches P S L
  | _, _, .nil => .nil
  | depth, env, .cons label head tail =>
    .cons label (RecGlobalType.substEnv depth env head)
      (RecGlobalType.Branches.substEnv depth env tail)
end

mutual
/-- The closed types denoted by the positions of a type in pre-order, under the closed types
`env` of the enclosing binders (innermost first); they mirror `rawNodes`. -/
private def RecGlobalType.closures {P S L : Type} :
    List (RecGlobalType P S L) → RecGlobalType P S L → List (RecGlobalType P S L)
  | _, .end => [.end]
  | env, .msg sender receiver payload next =>
    .msg sender receiver payload (RecGlobalType.substEnv 0 env next) ::
      RecGlobalType.closures env next
  | env, .choice sender receiver branches =>
    .choice sender receiver (RecGlobalType.Branches.substEnv 0 env branches) ::
      RecGlobalType.Branches.closures env branches
  | env, .mu body =>
    .mu (RecGlobalType.substEnv 1 env body) ::
      RecGlobalType.closures (.mu (RecGlobalType.substEnv 1 env body) :: env) body
  | env, .var index => [env.getD index (.var index)]

/-- The closed types denoted by the positions of the continuations of a branch list. -/
private def RecGlobalType.Branches.closures {P S L : Type} :
    List (RecGlobalType P S L) → RecGlobalType.Branches P S L → List (RecGlobalType P S L)
  | _, .nil => []
  | env, .cons _ head tail =>
    RecGlobalType.closures env head ++ RecGlobalType.Branches.closures env tail
end

mutual
/-- One closure per position. -/
private theorem RecGlobalType.length_closures {P S L : Type} :
    ∀ (env : List (RecGlobalType P S L)) (G : RecGlobalType P S L),
      (RecGlobalType.closures env G).length = G.nodeCount
  | _, .end => rfl
  | env, .msg _ _ _ next => by
    simp [RecGlobalType.closures, RecGlobalType.nodeCount, RecGlobalType.length_closures env next]
  | env, .choice _ _ branches => by
    simp [RecGlobalType.closures, RecGlobalType.nodeCount,
      RecGlobalType.Branches.length_closures env branches]
  | env, .mu body => by
    simp [RecGlobalType.closures, RecGlobalType.nodeCount, RecGlobalType.length_closures _ body]
  | _, .var _ => rfl

/-- One closure per position of a branch list. -/
private theorem RecGlobalType.Branches.length_closures {P S L : Type} :
    ∀ (env : List (RecGlobalType P S L)) (branches : RecGlobalType.Branches P S L),
      (RecGlobalType.Branches.closures env branches).length = branches.nodeCount
  | _, .nil => rfl
  | env, .cons _ head tail => by
    simp [RecGlobalType.Branches.closures, RecGlobalType.Branches.nodeCount,
      RecGlobalType.length_closures env head, RecGlobalType.Branches.length_closures env tail]
end

mutual
/-- One raw node per position. -/
private theorem RecGlobalType.length_rawNodes {P S L : Type} :
    ∀ (binders : List Nat) (start : Nat) (G : RecGlobalType P S L),
      (G.rawNodes binders start).length = G.nodeCount
  | _, _, .end => rfl
  | binders, start, .msg _ _ _ next => by
    simp [RecGlobalType.rawNodes, RecGlobalType.nodeCount,
      RecGlobalType.length_rawNodes binders _ next]
  | binders, start, .choice _ _ branches => by
    simp [RecGlobalType.rawNodes, RecGlobalType.nodeCount,
      RecGlobalType.Branches.length_rawNodes binders _ branches]
  | binders, start, .mu body => by
    simp [RecGlobalType.rawNodes, RecGlobalType.nodeCount,
      RecGlobalType.length_rawNodes _ _ body]
  | _, _, .var _ => rfl

/-- One raw node per position of a branch list. -/
private theorem RecGlobalType.Branches.length_rawNodes {P S L : Type} :
    ∀ (binders : List Nat) (start : Nat) (branches : RecGlobalType.Branches P S L),
      (branches.rawNodes binders start).length = branches.nodeCount
  | _, _, .nil => rfl
  | binders, start, .cons _ head tail => by
    simp [RecGlobalType.Branches.rawNodes, RecGlobalType.Branches.nodeCount,
      RecGlobalType.length_rawNodes binders start head,
      RecGlobalType.Branches.length_rawNodes binders _ tail]
end

/-- The first closure is the substituted type itself. -/
private theorem RecGlobalType.closures_head {P S L : Type} (env : List (RecGlobalType P S L))
    (G : RecGlobalType P S L) :
    (RecGlobalType.closures env G)[0]? = some (RecGlobalType.substEnv 0 env G) := by
  cases G <;> simp [RecGlobalType.closures, RecGlobalType.substEnv]

/-- A branch list has at most as many entries as positions. -/
private theorem RecGlobalType.Branches.length_entries_le {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L), branches.entries.length ≤ branches.nodeCount
  | .nil => le_rfl
  | .cons _ head tail => by
    have h1 := RecGlobalType.Branches.length_entries_le tail
    have h2 := head.nodeCount_pos
    simp only [RecGlobalType.Branches.entries, RecGlobalType.Branches.nodeCount,
      List.length_cons]
    omega

mutual
/-- Substitution of closed types closes the free indices. -/
private theorem RecGlobalType.closedAt_substEnv {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (depth : Nat) (env : List (RecGlobalType P S L)),
      G.closedAt (depth + env.length) = true → (∀ w ∈ env, w.closedAt 0 = true) →
        (RecGlobalType.substEnv depth env G).closedAt depth = true
  | .end, _, _, _, _ => rfl
  | .msg _ _ _ next, depth, env, hc, he =>
    RecGlobalType.closedAt_substEnv next depth env hc he
  | .choice _ _ branches, depth, env, hc, he =>
    RecGlobalType.Branches.closedAt_substEnv branches depth env hc he
  | .mu body, depth, env, hc, he =>
    RecGlobalType.closedAt_substEnv body (depth + 1) env (by
      have : depth + 1 + env.length = depth + env.length + 1 := by omega
      rw [this]
      exact hc) he
  | .var index, depth, env, hc, he => by
    simp only [RecGlobalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecGlobalType.substEnv]
    by_cases h1 : index < depth
    · simp only [h1, ↓reduceIte, RecGlobalType.closedAt, decide_eq_true_eq]
    · simp only [h1, ↓reduceIte]
      have h2 : index - depth < env.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      exact RecGlobalType.closedAt_mono _ 0 depth (Nat.zero_le _)
        (he _ (List.getElem_mem h2))

/-- Substitution of closed types in a branch list. -/
private theorem RecGlobalType.Branches.closedAt_substEnv {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L) (depth : Nat) (env : List (RecGlobalType P S L)),
      branches.closedAt (depth + env.length) = true → (∀ w ∈ env, w.closedAt 0 = true) →
        (RecGlobalType.Branches.substEnv depth env branches).closedAt depth = true
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, depth, env, hc, he => by
    simp only [RecGlobalType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecGlobalType.Branches.substEnv, RecGlobalType.Branches.closedAt,
      Bool.and_eq_true]
    exact ⟨RecGlobalType.closedAt_substEnv head depth env hc.1 he,
      RecGlobalType.Branches.closedAt_substEnv tail depth env hc.2 he⟩
end

mutual
/-- Substitution of closed types guarded at every count preserves guardedness. -/
private theorem RecGlobalType.guardedAt_substEnv {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (depth entered : Nat) (env : List (RecGlobalType P S L)),
      G.guardedAt entered = true → G.closedAt (depth + env.length) = true →
        (∀ w ∈ env, ∀ m, w.guardedAt m = true) →
          (RecGlobalType.substEnv depth env G).guardedAt entered = true
  | .end, _, _, _, _, _, _ => rfl
  | .msg _ _ _ next, depth, _, env, hg, hc, he =>
    RecGlobalType.guardedAt_substEnv next depth 0 env hg hc he
  | .choice _ _ branches, depth, _, env, hg, hc, he =>
    RecGlobalType.Branches.guardedAt_substEnv branches depth env hg hc he
  | .mu body, depth, entered, env, hg, hc, he =>
    RecGlobalType.guardedAt_substEnv body (depth + 1) (entered + 1) env hg (by
      have : depth + 1 + env.length = depth + env.length + 1 := by omega
      rw [this]
      exact hc) he
  | .var index, depth, entered, env, hg, hc, he => by
    simp only [RecGlobalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecGlobalType.substEnv]
    by_cases h1 : index < depth
    · simp only [h1, ↓reduceIte]
      exact hg
    · simp only [h1, ↓reduceIte]
      have h2 : index - depth < env.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      exact he _ (List.getElem_mem h2) entered

/-- Substitution in a branch list preserves guardedness. -/
private theorem RecGlobalType.Branches.guardedAt_substEnv {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L) (depth : Nat) (env : List (RecGlobalType P S L)),
      branches.guardedAt = true → branches.closedAt (depth + env.length) = true →
        (∀ w ∈ env, ∀ m, w.guardedAt m = true) →
          (RecGlobalType.Branches.substEnv depth env branches).guardedAt = true
  | .nil, _, _, _, _, _ => rfl
  | .cons _ head tail, depth, env, hg, hc, he => by
    simp only [RecGlobalType.Branches.guardedAt, RecGlobalType.Branches.closedAt,
      Bool.and_eq_true] at hg hc
    simp only [RecGlobalType.Branches.substEnv, RecGlobalType.Branches.guardedAt,
      Bool.and_eq_true]
    exact ⟨RecGlobalType.guardedAt_substEnv head depth 0 env hg.1 hc.1 he,
      RecGlobalType.Branches.guardedAt_substEnv tail depth env hg.2 hc.2 he⟩
end

mutual
/-- Substitution does not change a type with no free index at or above `index`. -/
private theorem RecGlobalType.substAt_of_closedAt {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (bound index : Nat) (value : RecGlobalType P S L),
      G.closedAt bound = true → bound ≤ index → G.substAt index value = G
  | .end, _, _, _, _, _ => rfl
  | .msg _ _ _ next, bound, index, value, hc, h => by
    simp only [RecGlobalType.substAt, RecGlobalType.substAt_of_closedAt next bound index value hc h]
  | .choice _ _ branches, bound, index, value, hc, h => by
    simp only [RecGlobalType.substAt,
      RecGlobalType.Branches.substAt_of_closedAt branches bound index value hc h]
  | .mu body, bound, index, value, hc, h => by
    simp only [RecGlobalType.substAt,
      RecGlobalType.substAt_of_closedAt body (bound + 1) (index + 1) _ hc (by omega)]
  | .var other, bound, index, value, hc, h => by
    simp only [RecGlobalType.closedAt, decide_eq_true_eq] at hc
    have h1 : other < index := by omega
    simp only [RecGlobalType.substAt, h1, ↓reduceIte]

/-- Substitution does not change a closed branch list. -/
private theorem RecGlobalType.Branches.substAt_of_closedAt {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L) (bound index : Nat) (value : RecGlobalType P S L),
      branches.closedAt bound = true → bound ≤ index → branches.substAt index value = branches
  | .nil, _, _, _, _, _ => rfl
  | .cons _ head tail, bound, index, value, hc, h => by
    simp only [RecGlobalType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecGlobalType.Branches.substAt,
      RecGlobalType.substAt_of_closedAt head bound index value hc.1 h,
      RecGlobalType.Branches.substAt_of_closedAt tail bound index value hc.2 h]
end

mutual
/-- Substituting for the innermost free index after a simultaneous substitution of the outer
ones is the simultaneous substitution of all of them. -/
private theorem RecGlobalType.substAt_substEnv {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (depth : Nat) (value : RecGlobalType P S L)
      (env : List (RecGlobalType P S L)),
      G.closedAt (depth + 1 + env.length) = true → value.closedAt 0 = true →
        (∀ w ∈ env, w.closedAt 0 = true) →
          (RecGlobalType.substEnv (depth + 1) env G).substAt depth value =
            RecGlobalType.substEnv depth (value :: env) G
  | .end, _, _, _, _, _, _ => rfl
  | .msg _ _ _ next, depth, value, env, hc, hv, he => by
    simp only [RecGlobalType.substEnv, RecGlobalType.substAt,
      RecGlobalType.substAt_substEnv next depth value env hc hv he]
  | .choice _ _ branches, depth, value, env, hc, hv, he => by
    simp only [RecGlobalType.substEnv, RecGlobalType.substAt,
      RecGlobalType.Branches.substAt_substEnv branches depth value env hc hv he]
  | .mu body, depth, value, env, hc, hv, he => by
    simp only [RecGlobalType.substEnv, RecGlobalType.substAt,
      RecGlobalType.liftAt_of_closedAt value 0 0 le_rfl hv]
    rw [RecGlobalType.substAt_substEnv body (depth + 1) value env (by
      have : depth + 1 + 1 + env.length = depth + 1 + env.length + 1 := by omega
      rw [this]
      exact hc) hv he]
  | .var index, depth, value, env, hc, hv, he => by
    simp only [RecGlobalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecGlobalType.substEnv]
    by_cases h1 : index < depth
    · have h2 : index < depth + 1 := by omega
      simp only [h2, h1, ↓reduceIte, RecGlobalType.substAt]
    · by_cases h2 : index = depth
      · subst h2
        simp [RecGlobalType.substAt]
      · have h3 : ¬ index < depth + 1 := by omega
        have h4 : index - (depth + 1) < env.length := by omega
        have h5 : index - depth = index - (depth + 1) + 1 := by omega
        simp only [h3, h1, ↓reduceIte, h5]
        rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4,
          Option.getD_some]
        exact RecGlobalType.substAt_of_closedAt _ 0 depth value
          (he _ (List.getElem_mem h4)) (Nat.zero_le _)

/-- The same composition for a branch list. -/
private theorem RecGlobalType.Branches.substAt_substEnv {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L) (depth : Nat) (value : RecGlobalType P S L)
      (env : List (RecGlobalType P S L)),
      branches.closedAt (depth + 1 + env.length) = true → value.closedAt 0 = true →
        (∀ w ∈ env, w.closedAt 0 = true) →
          (RecGlobalType.Branches.substEnv (depth + 1) env branches).substAt depth value =
            RecGlobalType.Branches.substEnv depth (value :: env) branches
  | .nil, _, _, _, _, _, _ => rfl
  | .cons _ head tail, depth, value, env, hc, hv, he => by
    simp only [RecGlobalType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecGlobalType.Branches.substEnv, RecGlobalType.Branches.substAt,
      RecGlobalType.substAt_substEnv head depth value env hc.1 hv he,
      RecGlobalType.Branches.substAt_substEnv tail depth value env hc.2 hv he]
end

mutual
/-- Substituting an empty environment does not change a type with no free index. -/
private theorem RecGlobalType.substEnv_nil {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (depth : Nat), G.closedAt depth = true →
      RecGlobalType.substEnv depth [] G = G
  | .end, _, _ => rfl
  | .msg _ _ _ next, depth, hc => by
    simp only [RecGlobalType.substEnv, RecGlobalType.substEnv_nil next depth hc]
  | .choice _ _ branches, depth, hc => by
    simp only [RecGlobalType.substEnv, RecGlobalType.Branches.substEnv_nil branches depth hc]
  | .mu body, depth, hc => by
    simp only [RecGlobalType.substEnv, RecGlobalType.substEnv_nil body (depth + 1) hc]
  | .var index, depth, hc => by
    simp only [RecGlobalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecGlobalType.substEnv, hc, ↓reduceIte]

/-- Substituting an empty environment in a branch list. -/
private theorem RecGlobalType.Branches.substEnv_nil {P S L : Type} :
    ∀ (branches : RecGlobalType.Branches P S L) (depth : Nat), branches.closedAt depth = true →
      RecGlobalType.Branches.substEnv depth [] branches = branches
  | .nil, _, _ => rfl
  | .cons _ head tail, depth, hc => by
    simp only [RecGlobalType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecGlobalType.Branches.substEnv, RecGlobalType.substEnv_nil head depth hc.1,
      RecGlobalType.Branches.substEnv_nil tail depth hc.2]
end

/-- Continuations of a closure branch list against the labelled successor positions of a raw
choice node, entry by entry. -/
private def RecGlobalType.BranchCorr {P S L : Type} (cl : List (RecGlobalType P S L)) :
    RecGlobalType.Branches P S L → List (L × Nat) → Prop
  | .nil, [] => True
  | .cons label head tail, (label', target) :: rest =>
    label = label' ∧ cl[target]? = some head ∧ RecGlobalType.BranchCorr cl tail rest
  | _, _ => False

/-- The meaning of one raw node against the closure list: the closure at the position is closed
and guarded, and the node's successors carry the closures of its continuations. -/
private def RecGlobalType.NodeOk {P S L : Type} (raw : List (RecGlobalType.Node P S L Nat))
    (cl : List (RecGlobalType P S L)) (position : Nat) : Prop :=
  ∃ c, cl[position]? = some c ∧ c.Closed ∧ c.Guarded ∧
    match raw[position]? with
    | some .end => c = .end
    | some (.msg sender receiver payload target) =>
      ∃ c', cl[target]? = some c' ∧ c = .msg sender receiver payload c'
    | some (.choice sender receiver targets) =>
      ∃ branches, c = .choice sender receiver branches ∧
        RecGlobalType.BranchCorr cl branches targets ∧ targets.length < raw.length
    | some (.alias target) =>
      ∃ c', cl[target]? = some c' ∧
        ((∃ body, c = .mu body ∧ target = position + 1 ∧ c' = c.unfold) ∨
          (c' = c ∧ target < position))
    | none => False

/-- The labelled successor positions of a branch list are one per entry. -/
private theorem RecGlobalType.length_branchTargets {P S L : Type} :
    ∀ (start : Nat) (entries : List (L × RecGlobalType P S L)),
      (RecGlobalType.branchTargets start entries).length = entries.length
  | _, [] => rfl
  | start, (_, head) :: rest => by
    simp [RecGlobalType.branchTargets, RecGlobalType.length_branchTargets _ rest]

/-- The closure of a type under a closed guarded environment is closed and guarded. -/
private theorem RecGlobalType.substEnv_closed_guarded {P S L : Type} (G : RecGlobalType P S L)
    (env : List (RecGlobalType P S L)) (entered : Nat) (he : ∀ w ∈ env, w.Closed ∧ w.Guarded)
    (hc : G.closedAt env.length = true) (hg : G.guardedAt entered = true) :
    (RecGlobalType.substEnv 0 env G).Closed ∧ (RecGlobalType.substEnv 0 env G).Guarded := by
  have hc' : G.closedAt (0 + env.length) = true := by rw [Nat.zero_add]; exact hc
  exact ⟨RecGlobalType.closedAt_substEnv G 0 env hc' fun w hw => (he w hw).1,
    RecGlobalType.guardedAt_substEnv G 0 0 env
      (RecGlobalType.guardedAt_mono G 0 entered (Nat.zero_le _) hg) hc'
      fun w hw m => RecGlobalType.guardedAt_of_closedAt w 0 (he w hw).1 (he w hw).2 m⟩

mutual
/-- Every position of a type laid out at `start` satisfies `NodeOk`, given the binder
positions and their closures. -/
private theorem RecGlobalType.nodeOk_segment {P S L : Type}
    (raw : List (RecGlobalType.Node P S L Nat)) (cl : List (RecGlobalType P S L)) :
    ∀ (G : RecGlobalType P S L) (binders : List Nat) (start entered : Nat)
      (env : List (RecGlobalType P S L)),
      binders.length = env.length →
      (∀ j (hj : j < binders.length), binders[j] < start ∧ cl[binders[j]]? = env[j]?) →
      (∀ w ∈ env, w.Closed ∧ w.Guarded) →
      G.closedAt env.length = true → G.guardedAt entered = true →
      (∀ k < G.nodeCount, raw[start + k]? = (G.rawNodes binders start)[k]? ∧
        cl[start + k]? = (RecGlobalType.closures env G)[k]?) →
      ∀ k < G.nodeCount, RecGlobalType.NodeOk raw cl (start + k)
  | .end, binders, start, entered, env, _, _, he, hc, hg, hseg => by
    intro k hk
    have hk0 : k = 0 := by simp [RecGlobalType.nodeCount] at hk; omega
    subst hk0
    obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecGlobalType.nodeCount])
    simp only [RecGlobalType.rawNodes, RecGlobalType.closures, List.getElem?_cons_zero] at hr hcl
    unfold RecGlobalType.NodeOk
    rw [hr]
    exact ⟨_, hcl, rfl, rfl, rfl⟩
  | .msg sender receiver payload next, binders, start, entered, env, hlen, hbind, he, hc, hg,
      hseg => by
    intro k hk
    rcases k with _ | k
    · obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecGlobalType.nodeCount])
      obtain ⟨-, hcl1⟩ := hseg 1 (by
        have := next.nodeCount_pos
        simp [RecGlobalType.nodeCount]
        omega)
      simp only [RecGlobalType.rawNodes, RecGlobalType.closures, List.getElem?_cons_zero]
        at hr hcl
      simp only [RecGlobalType.closures, List.getElem?_cons_succ,
        RecGlobalType.closures_head] at hcl1
      have hcg := RecGlobalType.substEnv_closed_guarded
        (.msg sender receiver payload next) env entered he hc hg
      unfold RecGlobalType.NodeOk
      rw [hr]
      exact ⟨_, hcl, hcg.1, hcg.2, _, hcl1, rfl⟩
    · have hk' : k < next.nodeCount := by simp [RecGlobalType.nodeCount] at hk; omega
      have := RecGlobalType.nodeOk_segment raw cl next binders (start + 1) 0 env hlen
        (fun j hj => ⟨by have := (hbind j hj).1; omega, (hbind j hj).2⟩) he hc hg
        (fun k' hk' => by
          obtain ⟨h1, h2⟩ := hseg (k' + 1) (by simp [RecGlobalType.nodeCount]; omega)
          simp only [RecGlobalType.rawNodes, RecGlobalType.closures,
            List.getElem?_cons_succ] at h1 h2
          rw [show start + 1 + k' = start + (k' + 1) by omega]
          exact ⟨h1, h2⟩) k hk'
      rwa [show start + 1 + k = start + (k + 1) by omega] at this
  | .choice sender receiver branches, binders, start, entered, env, hlen, hbind, he, hc, hg,
      hseg => by
    have hb := RecGlobalType.Branches.nodeOk_segment raw cl branches binders (start + 1) env hlen
      (fun j hj => ⟨by have := (hbind j hj).1; omega, (hbind j hj).2⟩) he hc hg
      (fun k' hk' => by
        obtain ⟨h1, h2⟩ := hseg (k' + 1) (by simp [RecGlobalType.nodeCount]; omega)
        simp only [RecGlobalType.rawNodes, RecGlobalType.closures,
          List.getElem?_cons_succ] at h1 h2
        rw [show start + 1 + k' = start + (k' + 1) by omega]
        exact ⟨h1, h2⟩)
    intro k hk
    rcases k with _ | k
    · obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecGlobalType.nodeCount])
      simp only [RecGlobalType.rawNodes, RecGlobalType.closures, List.getElem?_cons_zero]
        at hr hcl
      have hcg := RecGlobalType.substEnv_closed_guarded
        (.choice sender receiver branches) env entered he hc hg
      have hlast := (hseg branches.nodeCount (by simp [RecGlobalType.nodeCount])).1
      have hlen' : start + branches.nodeCount < raw.length := by
        by_contra hcon
        rw [List.getElem?_eq_none (by omega)] at hlast
        have : branches.nodeCount < (RecGlobalType.rawNodes binders start
            (.choice sender receiver branches)).length := by
          rw [RecGlobalType.length_rawNodes]
          simp [RecGlobalType.nodeCount]
        rw [List.getElem?_eq_getElem this] at hlast
        cases hlast
      unfold RecGlobalType.NodeOk
      rw [hr]
      refine ⟨_, hcl, hcg.1, hcg.2, _, rfl, hb.2, ?_⟩
      rw [RecGlobalType.length_branchTargets]
      have := RecGlobalType.Branches.length_entries_le branches
      omega
    · have hk' : k < branches.nodeCount := by simp [RecGlobalType.nodeCount] at hk; omega
      have := hb.1 k hk'
      rwa [show start + 1 + k = start + (k + 1) by omega] at this
  | .mu body, binders, start, entered, env, hlen, hbind, he, hc, hg, hseg => by
    obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecGlobalType.nodeCount])
    simp only [RecGlobalType.rawNodes, RecGlobalType.closures, List.getElem?_cons_zero]
      at hr hcl
    have hcg := RecGlobalType.substEnv_closed_guarded (.mu body) env entered he hc hg
    have hcg' : (RecGlobalType.mu (RecGlobalType.substEnv 1 env body)).Closed ∧
        (RecGlobalType.mu (RecGlobalType.substEnv 1 env body)).Guarded := hcg
    have he' : ∀ w ∈ (RecGlobalType.mu (RecGlobalType.substEnv 1 env body) :: env),
        w.Closed ∧ w.Guarded := by
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hcg'
      · exact he w hw
    intro k hk
    rcases k with _ | k
    · obtain ⟨-, hcl1⟩ := hseg 1 (by
        have := body.nodeCount_pos
        simp [RecGlobalType.nodeCount]
        omega)
      simp only [RecGlobalType.closures, List.getElem?_cons_succ,
        RecGlobalType.closures_head] at hcl1
      have hcomp := RecGlobalType.substAt_substEnv body 0
        (.mu (RecGlobalType.substEnv 1 env body)) env
        (by rw [Nat.zero_add, Nat.add_comm]; exact hc) hcg'.1 fun w hw => (he w hw).1
      unfold RecGlobalType.NodeOk
      rw [hr]
      exact ⟨_, hcl, hcg'.1, hcg'.2, _, hcl1,
        Or.inl ⟨_, rfl, rfl, hcomp.symm⟩⟩
    · have hk' : k < body.nodeCount := by simp [RecGlobalType.nodeCount] at hk; omega
      have := RecGlobalType.nodeOk_segment raw cl body (start :: binders) (start + 1)
        (entered + 1) (.mu (RecGlobalType.substEnv 1 env body) :: env)
        (by simp [hlen])
        (fun j hj => by
          rcases j with _ | j
          · exact ⟨by simp, by simpa using hcl⟩
          · have hj' : j < binders.length := by simpa using hj
            obtain ⟨h1, h2⟩ := hbind j hj'
            exact ⟨by simp; omega, by simpa using h2⟩)
        he' (by rw [List.length_cons]; exact hc) hg
        (fun k' hk' => by
          obtain ⟨h1, h2⟩ := hseg (k' + 1) (by simp [RecGlobalType.nodeCount]; omega)
          simp only [RecGlobalType.rawNodes, RecGlobalType.closures,
            List.getElem?_cons_succ] at h1 h2
          rw [show start + 1 + k' = start + (k' + 1) by omega]
          exact ⟨h1, h2⟩) k hk'
      rwa [show start + 1 + k = start + (k + 1) by omega] at this
  | .var index, binders, start, entered, env, hlen, hbind, he, hc, _, hseg => by
    intro k hk
    have hk0 : k = 0 := by simp [RecGlobalType.nodeCount] at hk; omega
    subst hk0
    obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecGlobalType.nodeCount])
    simp only [RecGlobalType.rawNodes, RecGlobalType.closures, List.getElem?_cons_zero] at hr hcl
    simp only [RecGlobalType.closedAt, decide_eq_true_eq] at hc
    have hi : index < binders.length := by omega
    obtain ⟨hlt, hbc⟩ := hbind index hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at hcl
    rw [List.getElem?_eq_getElem hc] at hbc
    unfold RecGlobalType.NodeOk
    rw [hr]
    exact ⟨_, hcl, (he _ (List.getElem_mem hc)).1, (he _ (List.getElem_mem hc)).2, _, hbc,
      Or.inr ⟨rfl, hlt⟩⟩

/-- Every position of a branch list laid out at `start` satisfies `NodeOk`, and the closures of
its entries correspond to their start positions. -/
private theorem RecGlobalType.Branches.nodeOk_segment {P S L : Type}
    (raw : List (RecGlobalType.Node P S L Nat)) (cl : List (RecGlobalType P S L)) :
    ∀ (branches : RecGlobalType.Branches P S L) (binders : List Nat) (start : Nat)
      (env : List (RecGlobalType P S L)),
      binders.length = env.length →
      (∀ j (hj : j < binders.length), binders[j] < start ∧ cl[binders[j]]? = env[j]?) →
      (∀ w ∈ env, w.Closed ∧ w.Guarded) →
      branches.closedAt env.length = true → branches.guardedAt = true →
      (∀ k < branches.nodeCount, raw[start + k]? = (branches.rawNodes binders start)[k]? ∧
        cl[start + k]? = (RecGlobalType.Branches.closures env branches)[k]?) →
      (∀ k < branches.nodeCount, RecGlobalType.NodeOk raw cl (start + k)) ∧
        RecGlobalType.BranchCorr cl (RecGlobalType.Branches.substEnv 0 env branches)
          (RecGlobalType.branchTargets start branches.entries)
  | .nil, _, _, _, _, _, _, _, _, _ => ⟨fun k hk => by
      simp [RecGlobalType.Branches.nodeCount] at hk, trivial⟩
  | .cons label head tail, binders, start, env, hlen, hbind, he, hc, hg, hseg => by
    simp only [RecGlobalType.Branches.closedAt, RecGlobalType.Branches.guardedAt,
      Bool.and_eq_true] at hc hg
    have hpos := head.nodeCount_pos
    have hhead := RecGlobalType.nodeOk_segment raw cl head binders start 0 env hlen hbind he
      hc.1 hg.1 (fun k hk => by
        obtain ⟨h1, h2⟩ := hseg k (by simp [RecGlobalType.Branches.nodeCount]; omega)
        simp only [RecGlobalType.Branches.rawNodes, RecGlobalType.Branches.closures] at h1 h2
        rw [List.getElem?_append_left (by rw [RecGlobalType.length_rawNodes]; exact hk)] at h1
        rw [List.getElem?_append_left (by rw [RecGlobalType.length_closures]; exact hk)] at h2
        exact ⟨h1, h2⟩)
    have htail := RecGlobalType.Branches.nodeOk_segment raw cl tail binders
      (start + head.nodeCount) env hlen
      (fun j hj => ⟨by have := (hbind j hj).1; omega, (hbind j hj).2⟩) he hc.2 hg.2
      (fun k hk => by
        obtain ⟨h1, h2⟩ := hseg (head.nodeCount + k)
          (by simp [RecGlobalType.Branches.nodeCount]; omega)
        simp only [RecGlobalType.Branches.rawNodes, RecGlobalType.Branches.closures] at h1 h2
        rw [List.getElem?_append_right (by rw [RecGlobalType.length_rawNodes]; omega),
          RecGlobalType.length_rawNodes] at h1
        rw [List.getElem?_append_right (by rw [RecGlobalType.length_closures]; omega),
          RecGlobalType.length_closures] at h2
        rw [show start + head.nodeCount + k = start + (head.nodeCount + k) by omega]
        simpa using And.intro h1 h2)
    refine ⟨fun k hk => ?_, ?_⟩
    · by_cases hk' : k < head.nodeCount
      · exact hhead k hk'
      · have := htail.1 (k - head.nodeCount) (by
          simp [RecGlobalType.Branches.nodeCount] at hk
          omega)
        rwa [show start + head.nodeCount + (k - head.nodeCount) = start + k by omega] at this
    · obtain ⟨-, h2⟩ := hseg 0 (by simp [RecGlobalType.Branches.nodeCount]; omega)
      simp only [RecGlobalType.Branches.closures, Nat.add_zero] at h2
      rw [List.getElem?_append_left (by rw [RecGlobalType.length_closures]; exact hpos),
        RecGlobalType.closures_head] at h2
      exact ⟨rfl, h2, htail.2⟩
end

/-- A type with no leading binder is its own head normal form. -/
private theorem RecGlobalType.hnf_of_leadingMus_eq_zero {P S L : Type} {G : RecGlobalType P S L}
    (h : G.leadingMus = 0) : G.hnf = G := by
  unfold RecGlobalType.hnf
  rw [h]
  rfl

/-- Unfolding a binder whose chain ends in a head keeps the head normal form. -/
private theorem RecGlobalType.hnf_unfold_of_headOk {P S L : Type} (body : RecGlobalType P S L)
    (h : (RecGlobalType.mu body).HeadOk) :
    (RecGlobalType.mu body).unfold.hnf = (RecGlobalType.mu body).hnf := by
  obtain ⟨-, h2⟩ := RecGlobalType.headOk_substAt body 0 (.mu body) h
  have h2' : (RecGlobalType.mu body).unfold.leadingMus = body.leadingMus := h2
  unfold RecGlobalType.hnf
  rw [h2']
  exact (Function.iterate_succ_apply _ _ _).symm

/-- The closure list entries match their labelled successors (`lookup` direction). -/
private theorem RecGlobalType.BranchCorr.lookup {P S L : Type} [DecidableEq L]
    {cl : List (RecGlobalType P S L)} :
    ∀ (branches : RecGlobalType.Branches P S L) (targets : List (L × Nat)) (label : L)
      (next : RecGlobalType P S L), RecGlobalType.BranchCorr cl branches targets →
      branches.lookup label = some next →
        ∃ target, labelLookup label targets = some target ∧ cl[target]? = some next
  | .nil, _, _, _, _, h => by simp [RecGlobalType.Branches.lookup] at h
  | .cons _ _ _, [], _, _, hb, _ => hb.elim
  | .cons entryLabel head tail, (label', target) :: rest, label, next, hb, h => by
    obtain ⟨rfl, h1, h2⟩ := hb
    by_cases hl : label = entryLabel
    · simp only [RecGlobalType.Branches.lookup, hl, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨target, by simp [labelLookup, hl], h1⟩
    · simp only [RecGlobalType.Branches.lookup, hl, ↓reduceIte] at h
      obtain ⟨t, ht1, ht2⟩ := RecGlobalType.BranchCorr.lookup tail rest label next h2 h
      exact ⟨t, by simp [labelLookup, hl, ht1], ht2⟩

/-- The closure list entries match their labelled successors (`labelLookup` direction). -/
private theorem RecGlobalType.BranchCorr.labelLookup {P S L : Type} [DecidableEq L]
    {cl : List (RecGlobalType P S L)} :
    ∀ (branches : RecGlobalType.Branches P S L) (targets : List (L × Nat)) (label : L)
      (target : Nat), RecGlobalType.BranchCorr cl branches targets →
      labelLookup label targets = some target →
        ∃ next, branches.lookup label = some next ∧ cl[target]? = some next
  | _, [], _, _, _, h => by simp [Cslib.SessionTypes.labelLookup] at h
  | .nil, _ :: _, _, _, hb, _ => hb.elim
  | .cons entryLabel head tail, (label', target') :: rest, label, target, hb, h => by
    obtain ⟨rfl, h1, h2⟩ := hb
    by_cases hl : label = entryLabel
    · simp only [Cslib.SessionTypes.labelLookup, hl, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨head, by simp [RecGlobalType.Branches.lookup, hl], h1⟩
    · simp only [Cslib.SessionTypes.labelLookup, hl, ↓reduceIte] at h
      obtain ⟨x, hx1, hx2⟩ := RecGlobalType.BranchCorr.labelLookup tail rest label target h2 h
      exact ⟨x, by simp [RecGlobalType.Branches.lookup, hl, hx1], hx2⟩

/-- `labelLookup` commutes with renaming the successors. -/
private theorem labelLookup_map {L α β : Type} [DecidableEq L] (f : α → β) (label : L) :
    ∀ (entries : List (L × α)),
      labelLookup label (entries.map fun entry => (entry.1, f entry.2)) =
        (labelLookup label entries).map f
  | [] => rfl
  | (entryLabel, value) :: rest => by
    by_cases hl : label = entryLabel
    · simp [labelLookup, hl]
    · simp [labelLookup, hl, labelLookup_map f label rest]

/-- Every position of the binding graph of a closed guarded type satisfies `NodeOk`. -/
private theorem RecGlobalType.nodeOk_resolve {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) :
    ∀ position < G.nodeCount,
      RecGlobalType.NodeOk (G.rawNodes [] 0) (RecGlobalType.closures [] G) position := by
  intro position hp
  have := RecGlobalType.nodeOk_segment (G.rawNodes [] 0) (RecGlobalType.closures [] G) G [] 0 0
    [] rfl (fun j hj => by simp at hj) (fun w hw => by simp at hw) hc hg
    (fun k _ => by simp) position hp
  simpa using this

/-- The root closure of a closed type is the type. -/
private theorem RecGlobalType.closures_root {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) : (RecGlobalType.closures [] G)[0]? = some G := by
  rw [RecGlobalType.closures_head, RecGlobalType.substEnv_nil G 0 hc]

/-- Measure for alias following: leading binders of the closure first, then the position. -/
private def RecGlobalType.aliasMeasure {P S L : Type} (G : RecGlobalType P S L)
    (position : Nat) : Nat :=
  ((RecGlobalType.closures [] G)[position]?.getD .end).leadingMus * G.nodeCount + position

/-- Following aliases from any node of the binding graph of a closed guarded type reaches a
non-alias node whose closure is the head normal form of the node's closure. -/
private theorem RecGlobalType.follow_resolve {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) :
    ∀ (fuel : Nat) (position : Fin G.resolve.size),
      (Finset.univ.filter (fun other : Fin G.resolve.size =>
        G.aliasMeasure other.val < G.aliasMeasure position.val)).card < fuel →
      ∃ (target : Nat) (node : RecGlobalType.Node P S L Nat) (c c' : RecGlobalType P S L),
        (G.rawNodes [] 0)[target]? = some node ∧ (∀ t, node ≠ .alias t) ∧
        G.resolve.follow fuel position =
          some (node.map fun index => ⟨index % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩) ∧
        (RecGlobalType.closures [] G)[position.val]? = some c ∧
        (RecGlobalType.closures [] G)[target]? = some c' ∧ c.hnf = c' ∧
        RecGlobalType.NodeOk (G.rawNodes [] 0) (RecGlobalType.closures [] G) target
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, position, h => by
    have hok := RecGlobalType.nodeOk_resolve hc hg position.val position.isLt
    have hok' := hok
    obtain ⟨c, hcl, hcc, hcg, hmatch⟩ := hok
    have hnode : G.resolve.node position = (((G.rawNodes [] 0)[position.val]?).getD .end).map
        fun index => ⟨index % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩ := rfl
    have hlen : (RecGlobalType.closures [] G).length = G.nodeCount :=
      RecGlobalType.length_closures [] G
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
        · have hhead := RecGlobalType.headOk_of_closedAt (.mu body) 0 hcc hcg
          obtain ⟨-, h2⟩ := RecGlobalType.headOk_substAt body 0 (.mu body) hhead
          have h2' : (RecGlobalType.mu body).unfold.leadingMus = body.leadingMus := h2
          rw [h2']
          simp only [RecGlobalType.leadingMus, Nat.add_mul, Nat.one_mul]
          omega
        · omega
      have hm1 : G.aliasMeasure target = c'.leadingMus * G.nodeCount + target := by
        simp [RecGlobalType.aliasMeasure, hcl']
      have hm2 : G.aliasMeasure position.val = c.leadingMus * G.nodeCount + position.val := by
        simp [RecGlobalType.aliasMeasure, hcl]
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
        RecGlobalType.follow_resolve hc hg fuel ⟨target, htarget⟩
          (lt_of_lt_of_le hcard (Nat.lt_succ_iff.mp h))
      rw [hcl'] at h4
      cases h4
      refine ⟨t', node', c, d', h1, h2, ?_, hcl, h5, ?_, h7⟩
      · simp only [RecGlobalType.Graph.follow]
        rw [hnode]
        simp only [Option.getD_some, RecGlobalType.Node.map]
        convert h3 using 2
        · exact Fin.ext (Nat.mod_eq_of_lt htarget)
        · rfl
      · rcases hstep with ⟨body, rfl, rfl, rfl⟩ | ⟨rfl, _⟩
        · rw [← RecGlobalType.hnf_unfold_of_headOk body
            (RecGlobalType.headOk_of_closedAt (.mu body) 0 hcc hcg)]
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
        hcl, RecGlobalType.hnf_of_leadingMus_eq_zero hzero, ?_⟩
      · simp only [RecGlobalType.Graph.follow]
        rw [hnode]
        simp [RecGlobalType.Node.map, hnodeAlias]
      · exact hok'

/-- A closure position is a node position. -/
private theorem RecGlobalType.lt_of_closures {P S L : Type} {G : RecGlobalType P S L}
    {position : Nat} {c : RecGlobalType P S L}
    (h : (RecGlobalType.closures [] G)[position]? = some c) : position < G.nodeCount := by
  rw [← RecGlobalType.length_closures [] G]
  exact (List.getElem?_eq_some_iff.1 h).1

/-- The head of any node of the binding graph of a closed guarded type: a non-alias raw node
whose closure is the head normal form of the node's closure. -/
private theorem RecGlobalType.head_resolve {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) (position : Fin G.resolve.size) :
    ∃ (target : Nat) (node : RecGlobalType.Node P S L Nat) (c c' : RecGlobalType P S L),
      (G.rawNodes [] 0)[target]? = some node ∧ (∀ t, node ≠ .alias t) ∧
      G.resolve.head position =
        some (node.map fun index => ⟨index % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩) ∧
      (RecGlobalType.closures [] G)[position.val]? = some c ∧
      (RecGlobalType.closures [] G)[target]? = some c' ∧ c.hnf = c' ∧
      RecGlobalType.NodeOk (G.rawNodes [] 0) (RecGlobalType.closures [] G) target := by
  apply RecGlobalType.follow_resolve hc hg
  refine lt_of_lt_of_le (Finset.card_lt_card ?_) (le_of_eq (Finset.card_univ.trans ?_))
  · exact Finset.filter_ssubset.2 ⟨position, Finset.mem_univ _, lt_irrefl _⟩
  · exact Fintype.card_fin _

/-- Adequacy of binding graphs: a closed guarded type is bisimilar to the root of its graph. -/
theorem RecGlobalType.resolve_adequate {P S L : Type} [DecidableEq L] {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) :
    _root_.Cslib.LTS.Bisimilarity RecGlobalType.obsLTS G.resolve.obsLTS G G.resolve.root := by
  refine ⟨fun t position => (RecGlobalType.closures [] G)[position.val]? = some t,
    RecGlobalType.closures_root hc, ?_⟩
  intro t position ht obs
  obtain ⟨target, node, c, c', hraw, hna, hhead, hcl, hcl', hhnf, hok⟩ :=
    RecGlobalType.head_resolve hc hg position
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
      | msg s r u x =>
        obtain ⟨_, _, h⟩ := hmatch
        cases h
      | choice s r ts =>
        obtain ⟨_, h, _⟩ := hmatch
        cases h
      | «alias» x => exact absurd rfl (hna x)
    | msg h1 =>
      rw [hhnf] at h1
      subst h1
      cases node with
      | «end» => cases hmatch
      | msg s r u x =>
        obtain ⟨c₂, hc₂, h⟩ := hmatch
        simp only [RecGlobalType.msg.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨_, .msg (by rw [hhead]; rfl),
          by simpa [Nat.mod_eq_of_lt (RecGlobalType.lt_of_closures hc₂)] using hc₂⟩
      | choice s r ts =>
        obtain ⟨_, h, _⟩ := hmatch
        cases h
      | «alias» x => exact absurd rfl (hna x)
    | choiceHead h1 =>
      rw [hhnf] at h1
      subst h1
      cases node with
      | «end» => cases hmatch
      | msg s r u x =>
        obtain ⟨_, _, h⟩ := hmatch
        cases h
      | choice s r ts =>
        obtain ⟨_, h, _⟩ := hmatch
        simp only [RecGlobalType.choice.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨position, .choiceHead (by rw [hhead]; rfl), ht⟩
      | «alias» x => exact absurd rfl (hna x)
    | choice h1 hl =>
      rw [hhnf] at h1
      subst h1
      cases node with
      | «end» => cases hmatch
      | msg s r u x =>
        obtain ⟨_, _, h⟩ := hmatch
        cases h
      | choice s r ts =>
        obtain ⟨_, h, hcorr, -⟩ := hmatch
        simp only [RecGlobalType.choice.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨x, hx1, hx2⟩ := RecGlobalType.BranchCorr.lookup _ ts _ _ hcorr hl
        refine ⟨⟨x % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩,
          .choice (by rw [hhead]; rfl) ?_, ?_⟩
        · exact (labelLookup_map (fun index : Nat =>
            (⟨index % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩ : Fin G.resolve.size)) _ ts).trans
            (by rw [hx1]; rfl)
        · simpa [Nat.mod_eq_of_lt (RecGlobalType.lt_of_closures hx2)] using hx2
      | «alias» x => exact absurd rfl (hna x)
  · intro q₁ htr
    cases htr with
    | done h1 =>
      rw [hhead] at h1
      cases node with
      | «end» =>
        have : c' = .end := hmatch
        exact ⟨t, .done (hhnf.trans this), ht⟩
      | msg s r u x => cases h1
      | choice s r ts => cases h1
      | «alias» x => cases h1
    | msg h1 =>
      rw [hhead] at h1
      cases node with
      | «end» => cases h1
      | msg s r u x =>
        simp only [RecGlobalType.Node.map, Option.some.injEq, RecGlobalType.Node.msg.injEq] at h1
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
        obtain ⟨c₂, hc₂, h⟩ := hmatch
        exact ⟨c₂, .msg (hhnf.trans h),
          by simpa [Nat.mod_eq_of_lt (RecGlobalType.lt_of_closures hc₂)] using hc₂⟩
      | choice s r ts => cases h1
      | «alias» x => cases h1
    | choiceHead h1 =>
      rw [hhead] at h1
      cases node with
      | «end» => cases h1
      | msg s r u x => cases h1
      | choice s r ts =>
        simp only [RecGlobalType.Node.map, Option.some.injEq,
          RecGlobalType.Node.choice.injEq] at h1
        obtain ⟨rfl, rfl, -⟩ := h1
        obtain ⟨bs, h, -, -⟩ := hmatch
        exact ⟨t, .choiceHead (hhnf.trans h), ht⟩
      | «alias» x => cases h1
    | choice h1 hl =>
      rw [hhead] at h1
      cases node with
      | «end» => cases h1
      | msg s r u x => cases h1
      | choice s r ts =>
        simp only [RecGlobalType.Node.map, Option.some.injEq,
          RecGlobalType.Node.choice.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        obtain ⟨bs, h, hcorr, -⟩ := hmatch
        have hl' := (labelLookup_map (fun index : Nat =>
          (⟨index % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩ : Fin G.resolve.size)) _
          ts).symm.trans hl
        obtain ⟨x, hx1, hx2⟩ := Option.map_eq_some_iff.1 hl'
        obtain ⟨y, hy1, hy2⟩ := RecGlobalType.BranchCorr.labelLookup bs ts _ x hcorr hx1
        subst hx2
        exact ⟨y, .choice (hhnf.trans h) hy1,
          by simpa [Nat.mod_eq_of_lt (RecGlobalType.lt_of_closures hy2)] using hy2⟩
      | «alias» x => cases h1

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

/-- Decision procedure for `TreeEq` on closed guarded recursive global types
(`treeEqB_iff`); it checks neither closedness, guardedness nor label validity. It explores
the pairs of graph nodes reachable from the two roots. The exploration bound is derived
from the two graph sizes (each pair is checked once and pushes at most one successor pair
per label). -/
def RecGlobalType.treeEqB {P S L : Type} [DecidableEq P] [DecidableEq S] [DecidableEq L]
    (G G' : RecGlobalType P S L) : Bool :=
  let graph := G.resolve
  let graph' := G'.resolve
  graph.explore graph' (1 + graph.size * graph'.size * (graph.size + graph'.size + 1))
    [(graph.root, graph'.root)] []

/-- A found label belongs to an entry. -/
private theorem labelLookup_mem {L α : Type} [DecidableEq L] (label : L) :
    ∀ (entries : List (L × α)) (value : α), labelLookup label entries = some value →
      (label, value) ∈ entries
  | [], _, h => by simp [labelLookup] at h
  | (entryLabel, entryValue) :: rest, value, h => by
    by_cases hl : label = entryLabel
    · simp only [labelLookup, hl, ↓reduceIte, Option.some.injEq] at h
      subst h hl
      exact List.mem_cons_self
    · simp only [labelLookup, hl, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (labelLookup_mem label rest value h)

/-- The label of every entry is found. -/
private theorem labelLookup_isSome_of_mem {L α : Type} [DecidableEq L] :
    ∀ (entries : List (L × α)) (entry : L × α), entry ∈ entries →
      (labelLookup entry.1 entries).isSome = true
  | [], _, h => by simp at h
  | (entryLabel, entryValue) :: rest, entry, h => by
    by_cases hl : entry.1 = entryLabel
    · simp [labelLookup, hl]
    · rcases List.mem_cons.1 h with rfl | h
      · exact absurd rfl hl
      · simp only [labelLookup, hl, ↓reduceIte]
        exact labelLookup_isSome_of_mem rest entry h

/-- Members of `labelPairs` are successors found under one label. -/
private theorem mem_labelPairs {L α β : Type} [DecidableEq L] {entries : List (L × α)}
    {entries' : List (L × β)} {pair : α × β} (h : pair ∈ labelPairs entries entries') :
    ∃ label, labelLookup label entries = some pair.1 ∧
      labelLookup label entries' = some pair.2 := by
  unfold labelPairs at h
  obtain ⟨entry, -, he⟩ := List.mem_filterMap.1 h
  revert he
  cases h1 : labelLookup entry.1 entries <;> cases h2 : labelLookup entry.1 entries' <;>
    simp only [reduceCtorEq, Option.some.injEq, false_implies]
  intro he
  subst he
  exact ⟨entry.1, h1, h2⟩

/-- Successors found under one label are in `labelPairs`. -/
private theorem labelPairs_mem {L α β : Type} [DecidableEq L] {entries : List (L × α)}
    {entries' : List (L × β)} {label : L} {a : α} {b : β}
    (ha : labelLookup label entries = some a) (hb : labelLookup label entries' = some b) :
    (a, b) ∈ labelPairs entries entries' := by
  unfold labelPairs
  refine List.mem_filterMap.2 ⟨(label, a), labelLookup_mem label entries a ha, ?_⟩
  simp [ha, hb]

/-- `labelPairs` has at most one pair per entry of its first argument. -/
private theorem length_labelPairs_le {L α β : Type} [DecidableEq L] (entries : List (L × α))
    (entries' : List (L × β)) : (labelPairs entries entries').length ≤ entries.length :=
  List.length_filterMap_le _ _

/-- `sameLabels` compares the two label sets. -/
private theorem sameLabels_iff {L α β : Type} [DecidableEq L] (entries : List (L × α))
    (entries' : List (L × β)) :
    sameLabels entries entries' = true ↔
      (∀ entry ∈ entries, (labelLookup entry.1 entries').isSome = true) ∧
        ∀ entry ∈ entries', (labelLookup entry.1 entries).isSome = true := by
  simp [sameLabels, List.all_eq_true]

/-- Following aliases never stops at an alias. -/
private theorem RecGlobalType.Graph.follow_ne_alias {P S L : Type}
    (graph : RecGlobalType.Graph P S L) :
    ∀ (fuel : Nat) (position target : Fin graph.size),
      graph.follow fuel position ≠ some (.alias target)
  | 0, _, _ => by simp [RecGlobalType.Graph.follow]
  | fuel + 1, position, target => by
    simp only [RecGlobalType.Graph.follow]
    cases h : graph.node position with
    | «alias» next => exact RecGlobalType.Graph.follow_ne_alias graph fuel next target
    | _ => simp

/-- The possible results of a successful head check. -/
private theorem RecGlobalType.Graph.pairCheck_eq_some {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {graph graph' : RecGlobalType.Graph P S L}
    {position : Fin graph.size} {position' : Fin graph'.size}
    {next : List (Fin graph.size × Fin graph'.size)}
    (h : graph.pairCheck graph' position position' = some next) :
    (graph.head position = none ∧ graph'.head position' = none ∧ next = []) ∨
    (graph.head position = some .end ∧ graph'.head position' = some .end ∧ next = []) ∨
    (∃ sender receiver payload a b, graph.head position = some (.msg sender receiver payload a) ∧
      graph'.head position' = some (.msg sender receiver payload b) ∧ next = [(a, b)]) ∨
    (∃ sender receiver targets targets',
      graph.head position = some (.choice sender receiver targets) ∧
      graph'.head position' = some (.choice sender receiver targets') ∧
      sameLabels targets targets' = true ∧ next = labelPairs targets targets') := by
  unfold RecGlobalType.Graph.pairCheck at h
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
          obtain ⟨rfl, rfl, rfl⟩ := hc
          exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl, rfl, (Option.some.inj h).symm⟩))
        · cases h
      · split at h
        · rename_i hc
          obtain ⟨rfl, rfl, hl⟩ := hc
          exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, hl, (Option.some.inj h).symm⟩))
        · cases h

/-- A successful head check answers every observation of the first node. -/
private theorem RecGlobalType.Graph.pairCheck_forward {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {graph graph' : RecGlobalType.Graph P S L}
    {position : Fin graph.size} {position' : Fin graph'.size}
    {next : List (Fin graph.size × Fin graph'.size)}
    (h : graph.pairCheck graph' position position' = some next) :
    ∀ obs a, graph.Edge position obs a → ∃ b, graph'.Edge position' obs b ∧
      ((a, b) ∈ next ∨ (a = position ∧ b = position')) := by
  intro obs a htr
  rcases RecGlobalType.Graph.pairCheck_eq_some h with
    ⟨h1, -, -⟩ | ⟨h1, h2, -⟩ | ⟨s, r, u, x, y, h1, h2, rfl⟩ | ⟨s, r, ts, ts', h1, h2, hl, rfl⟩
  · cases htr <;> simp_all
  · cases htr with
    | done _ => exact ⟨_, .done h2, Or.inr ⟨rfl, rfl⟩⟩
    | msg h3 => rw [h1] at h3; cases h3
    | choiceHead h3 => rw [h1] at h3; cases h3
    | choice h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | msg h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecGlobalType.Node.msg.injEq] at h3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
      exact ⟨_, .msg h2, Or.inl (List.mem_singleton.2 rfl)⟩
    | choiceHead h3 => rw [h1] at h3; cases h3
    | choice h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | msg h3 => rw [h1] at h3; cases h3
    | choiceHead h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecGlobalType.Node.choice.injEq] at h3
      obtain ⟨rfl, rfl, -⟩ := h3
      exact ⟨_, .choiceHead h2, Or.inr ⟨rfl, rfl⟩⟩
    | choice h3 h4 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecGlobalType.Node.choice.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
        (((sameLabels_iff _ ts').1 hl).1 _ (labelLookup_mem _ _ _ h4))
      exact ⟨b, .choice h2 hb, Or.inl (labelPairs_mem h4 hb)⟩

/-- A successful head check answers every observation of the second node. -/
private theorem RecGlobalType.Graph.pairCheck_backward {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {graph graph' : RecGlobalType.Graph P S L}
    {position : Fin graph.size} {position' : Fin graph'.size}
    {next : List (Fin graph.size × Fin graph'.size)}
    (h : graph.pairCheck graph' position position' = some next) :
    ∀ obs b, graph'.Edge position' obs b → ∃ a, graph.Edge position obs a ∧
      ((a, b) ∈ next ∨ (a = position ∧ b = position')) := by
  intro obs b htr
  rcases RecGlobalType.Graph.pairCheck_eq_some h with
    ⟨-, h1, -⟩ | ⟨h2, h1, -⟩ | ⟨s, r, u, x, y, h2, h1, rfl⟩ | ⟨s, r, ts, ts', h2, h1, hl, rfl⟩
  · cases htr <;> simp_all
  · cases htr with
    | done _ => exact ⟨_, .done h2, Or.inr ⟨rfl, rfl⟩⟩
    | msg h3 => rw [h1] at h3; cases h3
    | choiceHead h3 => rw [h1] at h3; cases h3
    | choice h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | msg h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecGlobalType.Node.msg.injEq] at h3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
      exact ⟨_, .msg h2, Or.inl (List.mem_singleton.2 rfl)⟩
    | choiceHead h3 => rw [h1] at h3; cases h3
    | choice h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | msg h3 => rw [h1] at h3; cases h3
    | choiceHead h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecGlobalType.Node.choice.injEq] at h3
      obtain ⟨rfl, rfl, -⟩ := h3
      exact ⟨_, .choiceHead h2, Or.inr ⟨rfl, rfl⟩⟩
    | choice h3 h4 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecGlobalType.Node.choice.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
        (((sameLabels_iff ts _).1 hl).2 _ (labelLookup_mem _ _ _ h4))
      exact ⟨a, .choice h2 ha, Or.inl (labelPairs_mem ha h4)⟩

/-- Inversion of a completion edge of a global binding graph. -/
private theorem RecGlobalType.Graph.edge_done_inv {P S L : Type} [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {position next : Fin graph.size}
    (h : graph.Edge position .done next) : graph.head position = some .end ∧ next = position := by
  cases h with
  | done h => exact ⟨h, rfl⟩

/-- Inversion of a message edge of a global binding graph. -/
private theorem RecGlobalType.Graph.edge_msg_inv {P S L : Type} [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {position next : Fin graph.size} {sender receiver : P}
    {payload : S} (h : graph.Edge position (.msg sender receiver payload) next) :
    graph.head position = some (.msg sender receiver payload next) := by
  cases h with
  | msg h => exact h

/-- Inversion of a choice-head edge of a global binding graph. -/
private theorem RecGlobalType.Graph.edge_choiceHead_inv {P S L : Type} [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {position next : Fin graph.size} {sender receiver : P}
    (h : graph.Edge position (.choiceHead sender receiver) next) :
    ∃ targets, graph.head position = some (.choice sender receiver targets) ∧ next = position := by
  cases h with
  | choiceHead h => exact ⟨_, h, rfl⟩

/-- Inversion of a labelled choice edge of a global binding graph. -/
private theorem RecGlobalType.Graph.edge_choice_inv {P S L : Type} [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {position next : Fin graph.size} {sender receiver : P}
    {label : L} (h : graph.Edge position (.choice sender receiver label) next) :
    ∃ targets, graph.head position = some (.choice sender receiver targets) ∧
      labelLookup label targets = some next := by
  cases h with
  | choice h1 h2 => exact ⟨_, h1, h2⟩

/-- Bisimilar nodes of two global binding graphs pass the head check, with bisimilar successor
pairs. -/
private theorem RecGlobalType.Graph.pairCheck_of_bisimilar {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {graph graph' : RecGlobalType.Graph P S L}
    {position : Fin graph.size} {position' : Fin graph'.size}
    (h : _root_.Cslib.LTS.Bisimilarity graph.obsLTS graph'.obsLTS position position') :
    ∃ next, graph.pairCheck graph' position position' = some next ∧
      ∀ pair ∈ next, _root_.Cslib.LTS.Bisimilarity graph.obsLTS graph'.obsLTS pair.1 pair.2 := by
  unfold RecGlobalType.Graph.pairCheck
  cases h1 : graph.head position with
  | none =>
    cases h2 : graph'.head position' with
    | none => exact ⟨[], rfl, by simp⟩
    | some node' =>
      exfalso
      cases node' with
      | «end» =>
        obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
          (RecGlobalType.Graph.Edge.done (graph := graph') h2)
        cases htr
        simp_all
      | msg s r u x =>
        obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
          (RecGlobalType.Graph.Edge.msg (graph := graph') h2)
        cases htr
        simp_all
      | choice s r ts =>
        obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
          (RecGlobalType.Graph.Edge.choiceHead (graph := graph') h2)
        cases htr
        simp_all
      | «alias» x => exact RecGlobalType.Graph.follow_ne_alias graph' _ _ x h2
  | some node =>
    cases node with
    | «end» =>
      obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecGlobalType.Graph.Edge.done (graph := graph) h1)
      obtain ⟨h2, -⟩ := RecGlobalType.Graph.edge_done_inv htr
      rw [h2]
      exact ⟨[], rfl, by simp⟩
    | msg s r u x =>
      obtain ⟨y, htr, hxy⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecGlobalType.Graph.Edge.msg (graph := graph) h1)
      rw [RecGlobalType.Graph.edge_msg_inv htr]
      exact ⟨[(x, y)], by simp, by simpa using hxy⟩
    | choice s r ts =>
      obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecGlobalType.Graph.Edge.choiceHead (graph := graph) h1)
      obtain ⟨ts', h2, -⟩ := RecGlobalType.Graph.edge_choiceHead_inv htr
      rw [h2]
      have hsame : sameLabels ts ts' = true := by
        refine (sameLabels_iff ts ts').2 ⟨fun entry he => ?_, fun entry he => ?_⟩
        · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (labelLookup_isSome_of_mem ts entry he)
          obtain ⟨_, htr', _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
            (RecGlobalType.Graph.Edge.choice (graph := graph) h1 ha)
          obtain ⟨ts'', h3, h4⟩ := RecGlobalType.Graph.edge_choice_inv htr'
          rw [h2] at h3
          simp only [Option.some.injEq, RecGlobalType.Node.choice.injEq, true_and] at h3
          subst h3
          rw [h4]
          rfl
        · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (labelLookup_isSome_of_mem ts' entry he)
          obtain ⟨_, htr', _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
            (RecGlobalType.Graph.Edge.choice (graph := graph') h2 hb)
          obtain ⟨ts'', h3, h4⟩ := RecGlobalType.Graph.edge_choice_inv htr'
          rw [h1] at h3
          simp only [Option.some.injEq, RecGlobalType.Node.choice.injEq, true_and] at h3
          subst h3
          rw [h4]
          rfl
      refine ⟨labelPairs ts ts', by simp [hsame], fun pair hp => ?_⟩
      obtain ⟨label, ha, hb⟩ := mem_labelPairs hp
      obtain ⟨y, htr', hxy⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecGlobalType.Graph.Edge.choice (graph := graph) h1 ha)
      obtain ⟨ts'', h3, h4⟩ := RecGlobalType.Graph.edge_choice_inv htr'
      rw [h2] at h3
      simp only [Option.some.injEq, RecGlobalType.Node.choice.injEq, true_and] at h3
      subst h3
      rw [hb] at h4
      cases h4
      exact hxy
    | «alias» x => exact absurd h1 (RecGlobalType.Graph.follow_ne_alias graph _ _ x)

/-- Soundness of the exploration: a `true` answer leaves a set of checked pairs closed under
successors and containing every pair that was seen or pending. -/
private theorem RecGlobalType.Graph.explore_sound {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] (graph graph' : RecGlobalType.Graph P S L) :
    ∀ (fuel : Nat) (work : List (Fin graph.size × Fin graph'.size)) (seen : List (Nat × Nat)),
      graph.explore graph' fuel work seen = true →
      (∀ a b, (a.val, b.val) ∈ seen → ∃ next, graph.pairCheck graph' a b = some next ∧
        ∀ pair ∈ next, (pair.1.val, pair.2.val) ∈ seen ∨ pair ∈ work) →
      ∃ seen' : List (Nat × Nat),
        (∀ a b, (a.val, b.val) ∈ seen' → ∃ next, graph.pairCheck graph' a b = some next ∧
          ∀ pair ∈ next, (pair.1.val, pair.2.val) ∈ seen') ∧
        ∀ pair : Fin graph.size × Fin graph'.size,
          ((pair.1.val, pair.2.val) ∈ seen ∨ pair ∈ work) → (pair.1.val, pair.2.val) ∈ seen'
  | 0, _, _, h, _ => by simp [RecGlobalType.Graph.explore] at h
  | _ + 1, [], seen, _, hinv => ⟨seen, fun a b hab => by
      obtain ⟨next, h1, h2⟩ := hinv a b hab
      exact ⟨next, h1, fun pair hp => (h2 pair hp).resolve_right (by simp)⟩,
      fun pair hp => hp.resolve_right (by simp)⟩
  | fuel + 1, (a, b) :: rest, seen, h, hinv => by
    simp only [RecGlobalType.Graph.explore] at h
    split at h
    · rename_i hcon
      have hmem : (a.val, b.val) ∈ seen := List.contains_iff_mem.1 hcon
      obtain ⟨seen', h1, h2⟩ := RecGlobalType.Graph.explore_sound graph graph' fuel rest seen h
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
        obtain ⟨seen', h1, h2⟩ := RecGlobalType.Graph.explore_sound graph graph' fuel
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
private theorem RecGlobalType.Graph.card_unseen {P S L : Type}
    (graph graph' : RecGlobalType.Graph P S L) (seen : List (Nat × Nat))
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
private theorem RecGlobalType.Graph.explore_complete {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] (graph graph' : RecGlobalType.Graph P S L) (bound : Nat)
    (hbound : ∀ a b next, graph.pairCheck graph' a b = some next → next.length ≤ bound) :
    ∀ (fuel : Nat) (work : List (Fin graph.size × Fin graph'.size)) (seen : List (Nat × Nat)),
      (∀ pair ∈ work, _root_.Cslib.LTS.Bisimilarity graph.obsLTS graph'.obsLTS pair.1 pair.2) →
      work.length + bound * (Finset.univ.filter (fun pair : Fin graph.size × Fin graph'.size =>
        (pair.1.val, pair.2.val) ∉ seen)).card < fuel →
      graph.explore graph' fuel work seen = true
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _, _, _ => rfl
  | fuel + 1, (a, b) :: rest, seen, hwork, hfuel => by
    simp only [RecGlobalType.Graph.explore]
    split
    · apply RecGlobalType.Graph.explore_complete graph graph' bound hbound fuel rest seen
        (fun pair hp => hwork pair (List.mem_cons_of_mem _ hp))
      simp only [List.length_cons] at hfuel
      omega
    · rename_i hcon
      have hnot : (a.val, b.val) ∉ seen := fun hm => hcon (List.contains_iff_mem.2 hm)
      obtain ⟨next, hnext, hbis⟩ :=
        RecGlobalType.Graph.pairCheck_of_bisimilar (hwork (a, b) List.mem_cons_self)
      rw [hnext]
      have hlen := hbound a b next hnext
      have hcard := RecGlobalType.Graph.card_unseen graph graph' seen a b hnot
      apply RecGlobalType.Graph.explore_complete graph graph' bound hbound fuel (next ++ rest)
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
private theorem RecGlobalType.length_choice_resolve {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) (position : Fin G.resolve.size) {sender receiver : P}
    {targets : List (L × Fin G.resolve.size)}
    (h : G.resolve.head position = some (.choice sender receiver targets)) :
    targets.length < G.resolve.size := by
  obtain ⟨target, node, c, c', hraw, -, hhead, -, -, -, hok⟩ :=
    RecGlobalType.head_resolve hc hg position
  rw [hhead] at h
  obtain ⟨d, -, -, -, hmatch⟩ := hok
  rw [hraw] at hmatch
  cases node with
  | choice s r ts =>
    simp only [RecGlobalType.Node.map, Option.some.injEq, RecGlobalType.Node.choice.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    obtain ⟨_, -, -, hlen⟩ := hmatch
    rw [List.length_map]
    rw [RecGlobalType.length_rawNodes] at hlen
    exact hlen
  | «end» => simp [RecGlobalType.Node.map] at h
  | msg s r u x => simp [RecGlobalType.Node.map] at h
  | «alias» x => simp [RecGlobalType.Node.map] at h

/-- Every successful head check on two binding graphs of closed guarded types yields at most
as many successor pairs as the two graphs have nodes together. -/
private theorem RecGlobalType.length_pairCheck_resolve {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {G G' : RecGlobalType P S L} (hc : G.Closed)
    (hg : G.Guarded) :
    ∀ a b next, G.resolve.pairCheck G'.resolve a b = some next →
      next.length ≤ G.resolve.size + G'.resolve.size := by
  intro a b next h
  have hn : G.resolve.size = G.nodeCount := rfl
  have h1 := G.nodeCount_pos
  rcases RecGlobalType.Graph.pairCheck_eq_some h with
    ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨_, _, _, _, _, -, -, rfl⟩ | ⟨_, _, ts, ts', hts, -, -, rfl⟩
  · simp
  · simp
  · simp only [List.length_singleton]
    omega
  · have := RecGlobalType.length_choice_resolve hc hg a hts
    have := length_labelPairs_le ts ts'
    omega

/-- `treeEqB` decides the observation relation `TreeEq` on closed guarded recursive global
types; it does not check label validity. -/
theorem RecGlobalType.treeEqB_iff {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {G G' : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded)
    (hc' : G'.Closed) (hg' : G'.Guarded) : G.treeEqB G' = true ↔ G.TreeEq G' := by
  have hG := RecGlobalType.resolve_adequate hc hg
  have hG' := RecGlobalType.resolve_adequate hc' hg'
  simp only [RecGlobalType.treeEqB]
  constructor
  · intro h
    obtain ⟨seen, hclosed, hroot⟩ := RecGlobalType.Graph.explore_sound _ _ _ _ _ h
      (fun a b hab => by simp at hab)
    have hbis : _root_.Cslib.LTS.Bisimilarity G.resolve.obsLTS G'.resolve.obsLTS
        G.resolve.root G'.resolve.root := by
      refine ⟨fun a b => (a.val, b.val) ∈ seen, hroot _ (Or.inr (List.mem_singleton.2 rfl)), ?_⟩
      intro a b hab obs
      obtain ⟨next, hnext, hsucc⟩ := hclosed a b hab
      refine ⟨fun a' htr => ?_, fun b' htr => ?_⟩
      · obtain ⟨b', h1, h2⟩ := RecGlobalType.Graph.pairCheck_forward hnext obs a' htr
        refine ⟨b', h1, ?_⟩
        rcases h2 with h2 | ⟨rfl, rfl⟩
        · exact hsucc _ h2
        · exact hab
      · obtain ⟨a', h1, h2⟩ := RecGlobalType.Graph.pairCheck_backward hnext obs b' htr
        refine ⟨a', h1, ?_⟩
        rcases h2 with h2 | ⟨rfl, rfl⟩
        · exact hsucc _ h2
        · exact hab
    exact _root_.Cslib.LTS.Bisimilarity.trans hG
      (_root_.Cslib.LTS.Bisimilarity.trans hbis (_root_.Cslib.LTS.Bisimilarity.symm hG'))
  · intro h
    have hbis := _root_.Cslib.LTS.Bisimilarity.trans (_root_.Cslib.LTS.Bisimilarity.symm hG)
      (_root_.Cslib.LTS.Bisimilarity.trans h hG')
    apply RecGlobalType.Graph.explore_complete _ _ _ (RecGlobalType.length_pairCheck_resolve hc hg)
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

mutual
/-- Entries of a recursive global branch list are nonempty exactly for `cons`. -/
private theorem RecLocalType.Branches.labels_eq_nil_iff {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L), branches.labels = [] ↔ branches = .nil
  | .nil => by simp [RecLocalType.Branches.labels, RecLocalType.Branches.entries]
  | .cons _ _ _ => by simp [RecLocalType.Branches.labels, RecLocalType.Branches.entries]
end

/-- Labels of a `cons` branch list. -/
private theorem RecLocalType.Branches.labels_cons {P S L : Type} (label : L)
    (head : RecLocalType P S L) (tail : RecLocalType.Branches P S L) :
    (RecLocalType.Branches.cons label head tail).labels = label :: tail.labels := by
  simp [RecLocalType.Branches.labels, RecLocalType.Branches.entries]

mutual
/-- The Boolean checker decides label validity (term part of the mutual induction). -/
private theorem RecLocalType.labelsCheck_iff_aux {P S L : Type} [DecidableEq L] :
    ∀ (G : RecLocalType P S L), G.labelsCheck = true ↔ G.LabelsValid
  | .end => by simp [RecLocalType.labelsCheck, RecLocalType.LabelsValid.end]
  | .send _ _ next => by
    rw [show (RecLocalType.send _ _ next).labelsCheck = next.labelsCheck from rfl,
      RecLocalType.labelsCheck_iff_aux next]
    exact ⟨RecLocalType.LabelsValid.send, fun h => by cases h; assumption⟩
  | .recv _ _ next => by
    rw [show (RecLocalType.recv _ _ next).labelsCheck = next.labelsCheck from rfl,
      RecLocalType.labelsCheck_iff_aux next]
    exact ⟨RecLocalType.LabelsValid.recv, fun h => by cases h; assumption⟩
  | .select _ branches => by
    have ih := RecLocalType.Branches.labelsCheck_iff_aux branches
    have hnodup := RecLocalType.Branches.labels_nodup_of_labelsValid branches
    simp only [RecLocalType.labelsCheck, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨⟨hne, _⟩, hv⟩
      exact RecLocalType.LabelsValid.select
        (fun h => hne ((RecLocalType.Branches.labels_eq_nil_iff branches).2 h)) hv
    · intro h
      cases h with
      | select hne hv =>
        exact ⟨⟨fun h => hne ((RecLocalType.Branches.labels_eq_nil_iff branches).1 h),
          hnodup hv⟩, hv⟩
  | .branch _ branches => by
    have ih := RecLocalType.Branches.labelsCheck_iff_aux branches
    have hnodup := RecLocalType.Branches.labels_nodup_of_labelsValid branches
    simp only [RecLocalType.labelsCheck, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨⟨hne, _⟩, hv⟩
      exact RecLocalType.LabelsValid.branch
        (fun h => hne ((RecLocalType.Branches.labels_eq_nil_iff branches).2 h)) hv
    · intro h
      cases h with
      | branch hne hv =>
        exact ⟨⟨fun h => hne ((RecLocalType.Branches.labels_eq_nil_iff branches).1 h),
          hnodup hv⟩, hv⟩
  | .mu body => by
    rw [show (RecLocalType.mu body).labelsCheck = body.labelsCheck from rfl,
      RecLocalType.labelsCheck_iff_aux body]
    exact ⟨RecLocalType.LabelsValid.mu, fun h => by cases h; assumption⟩
  | .var _ => by simp [RecLocalType.labelsCheck, RecLocalType.LabelsValid.var]

/-- The Boolean checker decides label validity (branch part of the mutual induction). -/
private theorem RecLocalType.Branches.labelsCheck_iff_aux {P S L : Type} [DecidableEq L] :
    ∀ (branches : RecLocalType.Branches P S L),
      branches.labelsCheck = true ↔ branches.LabelsValid
  | .nil => by simp [RecLocalType.Branches.labelsCheck, RecLocalType.Branches.LabelsValid.nil]
  | .cons label head tail => by
    have ih := RecLocalType.labelsCheck_iff_aux head
    have ih' := RecLocalType.Branches.labelsCheck_iff_aux tail
    simp only [RecLocalType.Branches.labelsCheck, Bool.and_eq_true, decide_eq_true_eq, ih, ih']
    constructor
    · rintro ⟨⟨hl, hh⟩, ht⟩
      exact RecLocalType.Branches.LabelsValid.cons hl hh ht
    · intro h
      cases h with
      | cons hl hh ht => exact ⟨⟨hl, hh⟩, ht⟩

/-- Label-valid branch lists have distinct labels. -/
private theorem RecLocalType.Branches.labels_nodup_of_labelsValid {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L), branches.LabelsValid → branches.labels.Nodup
  | .nil, _ => by simp [RecLocalType.Branches.labels, RecLocalType.Branches.entries]
  | .cons label head tail, h => by
    cases h with
    | cons hl _ ht =>
      rw [RecLocalType.Branches.labels_cons]
      exact List.nodup_cons.2 ⟨hl, RecLocalType.Branches.labels_nodup_of_labelsValid tail ht⟩
end

/-- The Boolean checker decides label validity of recursive local types. -/
theorem RecLocalType.labelsCheck_iff {P S L : Type} [DecidableEq L] (T : RecLocalType P S L) :
    T.labelsCheck = true ↔ T.LabelsValid := by
  exact RecLocalType.labelsCheck_iff_aux T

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

mutual
/-- Closedness is monotone in the number of enclosing binders. -/
private theorem RecLocalType.closedAt_mono {P S L : Type} :
    ∀ (G : RecLocalType P S L) (m n : Nat), m ≤ n → G.closedAt m = true →
      G.closedAt n = true
  | .end, _, _, _, _ => rfl
  | .send _ _ next, m, n, h, hc => RecLocalType.closedAt_mono next m n h hc
  | .recv _ _ next, m, n, h, hc => RecLocalType.closedAt_mono next m n h hc
  | .select _ branches, m, n, h, hc => RecLocalType.Branches.closedAt_mono branches m n h hc
  | .branch _ branches, m, n, h, hc => RecLocalType.Branches.closedAt_mono branches m n h hc
  | .mu body, m, n, h, hc => RecLocalType.closedAt_mono body (m + 1) (n + 1) (by omega) hc
  | .var _, _, _, h, hc => by
    simp only [RecLocalType.closedAt, decide_eq_true_eq] at hc ⊢
    omega

/-- Closedness of branch lists is monotone in the number of enclosing binders. -/
private theorem RecLocalType.Branches.closedAt_mono {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (m n : Nat), m ≤ n →
      branches.closedAt m = true → branches.closedAt n = true
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, m, n, h, hc => by
    simp only [RecLocalType.Branches.closedAt, Bool.and_eq_true] at hc ⊢
    exact ⟨RecLocalType.closedAt_mono head m n h hc.1,
      RecLocalType.Branches.closedAt_mono tail m n h hc.2⟩
end

mutual
/-- Shifting does not change a type closed under at most `cutoff` binders. -/
private theorem RecLocalType.liftAt_of_closedAt {P S L : Type} :
    ∀ (G : RecLocalType P S L) (bound cutoff : Nat), bound ≤ cutoff →
      G.closedAt bound = true → G.liftAt cutoff = G
  | .end, _, _, _, _ => rfl
  | .send _ _ next, bound, cutoff, h, hc => by
    rw [show (RecLocalType.send _ _ next).liftAt cutoff = .send _ _ (next.liftAt cutoff)
      from rfl, RecLocalType.liftAt_of_closedAt next bound cutoff h hc]
  | .recv _ _ next, bound, cutoff, h, hc => by
    rw [show (RecLocalType.recv _ _ next).liftAt cutoff = .recv _ _ (next.liftAt cutoff)
      from rfl, RecLocalType.liftAt_of_closedAt next bound cutoff h hc]
  | .select _ branches, bound, cutoff, h, hc => by
    rw [show (RecLocalType.select _ branches).liftAt cutoff =
      .select _ (branches.liftAt cutoff) from rfl,
      RecLocalType.Branches.liftAt_of_closedAt branches bound cutoff h hc]
  | .branch _ branches, bound, cutoff, h, hc => by
    rw [show (RecLocalType.branch _ branches).liftAt cutoff =
      .branch _ (branches.liftAt cutoff) from rfl,
      RecLocalType.Branches.liftAt_of_closedAt branches bound cutoff h hc]
  | .mu body, bound, cutoff, h, hc => by
    rw [show (RecLocalType.mu body).liftAt cutoff = .mu (body.liftAt (cutoff + 1)) from rfl,
      RecLocalType.liftAt_of_closedAt body (bound + 1) (cutoff + 1) (by omega) hc]
  | .var index, bound, cutoff, h, hc => by
    simp only [RecLocalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecLocalType.liftAt]
    have h1 : ¬ cutoff ≤ index := by omega
    simp only [h1, ↓reduceIte]

/-- Shifting does not change a branch list closed under at most `cutoff` binders. -/
private theorem RecLocalType.Branches.liftAt_of_closedAt {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (bound cutoff : Nat), bound ≤ cutoff →
      branches.closedAt bound = true → branches.liftAt cutoff = branches
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, bound, cutoff, h, hc => by
    simp only [RecLocalType.Branches.closedAt, Bool.and_eq_true] at hc
    rw [show (RecLocalType.Branches.cons _ head tail).liftAt cutoff =
      .cons _ (head.liftAt cutoff) (tail.liftAt cutoff) from rfl,
      RecLocalType.liftAt_of_closedAt head bound cutoff h hc.1,
      RecLocalType.Branches.liftAt_of_closedAt tail bound cutoff h hc.2]
end

mutual
/-- Substituting a closed type for index `index` leaves `index` binders to close. -/
private theorem RecLocalType.closedAt_substAt {P S L : Type} :
    ∀ (G : RecLocalType P S L) (index : Nat) (value : RecLocalType P S L),
      G.closedAt (index + 1) = true → value.closedAt 0 = true →
        (G.substAt index value).closedAt index = true
  | .end, _, _, _, _ => rfl
  | .send _ _ next, index, value, hc, hv =>
    RecLocalType.closedAt_substAt next index value hc hv
  | .recv _ _ next, index, value, hc, hv =>
    RecLocalType.closedAt_substAt next index value hc hv
  | .select _ branches, index, value, hc, hv =>
    RecLocalType.Branches.closedAt_substAt branches index value hc hv
  | .branch _ branches, index, value, hc, hv =>
    RecLocalType.Branches.closedAt_substAt branches index value hc hv
  | .mu body, index, value, hc, hv => by
    change (body.substAt (index + 1) (value.liftAt 0)).closedAt (index + 1) = true
    rw [RecLocalType.liftAt_of_closedAt value 0 0 le_rfl hv]
    exact RecLocalType.closedAt_substAt body (index + 1) value hc hv
  | .var other, index, value, hc, hv => by
    simp only [RecLocalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecLocalType.substAt]
    by_cases h1 : other < index
    · simp only [h1, ↓reduceIte]
      simpa [RecLocalType.closedAt] using h1
    · have h2 : other = index := by omega
      subst h2
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact RecLocalType.closedAt_mono value 0 other (Nat.zero_le _) hv

/-- Substitution of a closed type in a branch list. -/
private theorem RecLocalType.Branches.closedAt_substAt {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (index : Nat) (value : RecLocalType P S L),
      branches.closedAt (index + 1) = true → value.closedAt 0 = true →
        (branches.substAt index value).closedAt index = true
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, index, value, hc, hv => by
    simp only [RecLocalType.Branches.closedAt, Bool.and_eq_true] at hc
    change (head.substAt index value).closedAt index &&
      (tail.substAt index value).closedAt index = true
    rw [RecLocalType.closedAt_substAt head index value hc.1 hv,
      RecLocalType.Branches.closedAt_substAt tail index value hc.2 hv]
    rfl
end

/-- Unfolding preserves closedness. -/
theorem RecLocalType.closed_unfold {P S L : Type} {T : RecLocalType P S L} (hc : T.Closed) :
    T.unfold.Closed := by
  cases T with
  | mu body => exact RecLocalType.closedAt_substAt body 0 (.mu body) hc hc
  | _ => exact hc

mutual
/-- Guardedness is antitone in the number of binders entered since the last prefix. -/
private theorem RecLocalType.guardedAt_mono {P S L : Type} :
    ∀ (G : RecLocalType P S L) (m n : Nat), m ≤ n → G.guardedAt n = true →
      G.guardedAt m = true
  | .end, _, _, _, _ => rfl
  | .send _ _ _, _, _, _, hg => hg
  | .recv _ _ _, _, _, _, hg => hg
  | .select _ _, _, _, _, hg => hg
  | .branch _ _, _, _, _, hg => hg
  | .mu body, m, n, h, hg => RecLocalType.guardedAt_mono body (m + 1) (n + 1) (by omega) hg
  | .var _, _, _, h, hg => by
    simp only [RecLocalType.guardedAt, decide_eq_true_eq] at hg ⊢
    omega
end

/-- A type closed and guarded under `bound` binders is guarded at every count: no variable
occurs before its first action prefix. -/
private theorem RecLocalType.guardedAt_of_closedAt {P S L : Type} :
    ∀ (G : RecLocalType P S L) (bound : Nat), G.closedAt bound = true →
      G.guardedAt bound = true → ∀ entered, G.guardedAt entered = true
  | .end, _, _, _, _ => rfl
  | .send _ _ _, _, _, hg, _ => hg
  | .recv _ _ _, _, _, hg, _ => hg
  | .select _ _, _, _, hg, _ => hg
  | .branch _ _, _, _, hg, _ => hg
  | .mu body, bound, hc, hg, entered =>
    RecLocalType.guardedAt_of_closedAt body (bound + 1) hc hg (entered + 1)
  | .var _, _, hc, hg, _ => by
    simp only [RecLocalType.closedAt, RecLocalType.guardedAt, decide_eq_true_eq] at hc hg
    omega

mutual
/-- Substituting a closed type guarded at every count preserves guardedness. -/
private theorem RecLocalType.guardedAt_substAt {P S L : Type} :
    ∀ (G : RecLocalType P S L) (index entered : Nat) (value : RecLocalType P S L),
      G.guardedAt entered = true → G.closedAt (index + 1) = true → value.closedAt 0 = true →
        (∀ m, value.guardedAt m = true) → (G.substAt index value).guardedAt entered = true
  | .end, _, _, _, _, _, _, _ => rfl
  | .send _ _ next, index, _, value, hg, hc, hv, hvg =>
    RecLocalType.guardedAt_substAt next index 0 value hg hc hv hvg
  | .recv _ _ next, index, _, value, hg, hc, hv, hvg =>
    RecLocalType.guardedAt_substAt next index 0 value hg hc hv hvg
  | .select _ branches, index, _, value, hg, hc, hv, hvg =>
    RecLocalType.Branches.guardedAt_substAt branches index value hg hc hv hvg
  | .branch _ branches, index, _, value, hg, hc, hv, hvg =>
    RecLocalType.Branches.guardedAt_substAt branches index value hg hc hv hvg
  | .mu body, index, entered, value, hg, hc, hv, hvg => by
    change (body.substAt (index + 1) (value.liftAt 0)).guardedAt (entered + 1) = true
    rw [RecLocalType.liftAt_of_closedAt value 0 0 le_rfl hv]
    exact RecLocalType.guardedAt_substAt body (index + 1) (entered + 1) value hg hc hv hvg
  | .var other, index, entered, value, hg, hc, _, hvg => by
    simp only [RecLocalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecLocalType.substAt]
    by_cases h1 : other < index
    · simp only [h1, ↓reduceIte]
      exact hg
    · have h2 : other = index := by omega
      subst h2
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact hvg entered

/-- Substitution in a branch list preserves guardedness. -/
private theorem RecLocalType.Branches.guardedAt_substAt {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (index : Nat) (value : RecLocalType P S L),
      branches.guardedAt = true → branches.closedAt (index + 1) = true →
        value.closedAt 0 = true → (∀ m, value.guardedAt m = true) →
          (branches.substAt index value).guardedAt = true
  | .nil, _, _, _, _, _, _ => rfl
  | .cons _ head tail, index, value, hg, hc, hv, hvg => by
    simp only [RecLocalType.Branches.guardedAt, RecLocalType.Branches.closedAt,
      Bool.and_eq_true] at hg hc
    change (head.substAt index value).guardedAt 0 && (tail.substAt index value).guardedAt = true
    rw [RecLocalType.guardedAt_substAt head index 0 value hg.1 hc.1 hv hvg,
      RecLocalType.Branches.guardedAt_substAt tail index value hg.2 hc.2 hv hvg]
    rfl
end

/-- Unfolding a closed guarded type preserves guardedness. -/
theorem RecLocalType.guarded_unfold {P S L : Type} {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) : T.unfold.Guarded := by
  cases T with
  | mu body =>
    exact RecLocalType.guardedAt_substAt body 0 0 (.mu body)
      (RecLocalType.guardedAt_mono body 0 1 (Nat.zero_le _) hg) hc hc
      (RecLocalType.guardedAt_of_closedAt (.mu body) 0 hc hg)
  | _ => exact hg

mutual
/-- Shifting does not change labels. -/
private theorem RecLocalType.Branches.labels_liftAt {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (cutoff : Nat),
      (branches.liftAt cutoff).labels = branches.labels
  | .nil, _ => rfl
  | .cons label _ tail, cutoff => by
    change (RecLocalType.Branches.cons label _ (tail.liftAt cutoff)).labels = _
    rw [RecLocalType.Branches.labels_cons, RecLocalType.Branches.labels_cons,
      RecLocalType.Branches.labels_liftAt tail cutoff]
end

mutual
/-- Substitution does not change labels. -/
private theorem RecLocalType.Branches.labels_substAt {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (index : Nat) (value : RecLocalType P S L),
      (branches.substAt index value).labels = branches.labels
  | .nil, _, _ => rfl
  | .cons label _ tail, index, value => by
    change (RecLocalType.Branches.cons label _ (tail.substAt index value)).labels = _
    rw [RecLocalType.Branches.labels_cons, RecLocalType.Branches.labels_cons,
      RecLocalType.Branches.labels_substAt tail index value]
end

mutual
/-- Shifting preserves label validity. -/
private theorem RecLocalType.labelsValid_liftAt {P S L : Type} :
    ∀ (G : RecLocalType P S L) (cutoff : Nat), G.LabelsValid → (G.liftAt cutoff).LabelsValid
  | .end, _, h => h
  | .send _ _ next, cutoff, h => by
    cases h with
    | send h => exact RecLocalType.LabelsValid.send (RecLocalType.labelsValid_liftAt next cutoff h)
  | .recv _ _ next, cutoff, h => by
    cases h with
    | recv h => exact RecLocalType.LabelsValid.recv (RecLocalType.labelsValid_liftAt next cutoff h)
  | .select _ branches, cutoff, h => by
    cases h with
    | select hne h =>
      refine RecLocalType.LabelsValid.select ?_
        (RecLocalType.Branches.labelsValid_liftAt branches cutoff h)
      cases branches with
      | nil => exact absurd rfl hne
      | cons _ _ _ => exact fun h => by simp [RecLocalType.Branches.liftAt] at h
  | .branch _ branches, cutoff, h => by
    cases h with
    | branch hne h =>
      refine RecLocalType.LabelsValid.branch ?_
        (RecLocalType.Branches.labelsValid_liftAt branches cutoff h)
      cases branches with
      | nil => exact absurd rfl hne
      | cons _ _ _ => exact fun h => by simp [RecLocalType.Branches.liftAt] at h
  | .mu body, cutoff, h => by
    cases h with
    | mu h => exact RecLocalType.LabelsValid.mu (RecLocalType.labelsValid_liftAt body _ h)
  | .var index, cutoff, _ => by
    simp only [RecLocalType.liftAt]
    split <;> exact RecLocalType.LabelsValid.var

/-- Shifting preserves label validity of branch lists. -/
private theorem RecLocalType.Branches.labelsValid_liftAt {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (cutoff : Nat),
      branches.LabelsValid → (branches.liftAt cutoff).LabelsValid
  | .nil, _, h => h
  | .cons _ head tail, cutoff, h => by
    cases h with
    | cons hl hh ht =>
      exact RecLocalType.Branches.LabelsValid.cons
        (by rw [RecLocalType.Branches.labels_liftAt]; exact hl)
        (RecLocalType.labelsValid_liftAt head cutoff hh)
        (RecLocalType.Branches.labelsValid_liftAt tail cutoff ht)
end

mutual
/-- Substituting a label-valid type preserves label validity. -/
private theorem RecLocalType.labelsValid_substAt {P S L : Type} :
    ∀ (G : RecLocalType P S L) (index : Nat) (value : RecLocalType P S L),
      G.LabelsValid → value.LabelsValid → (G.substAt index value).LabelsValid
  | .end, _, _, h, _ => h
  | .send _ _ next, index, value, h, hv => by
    cases h with
    | send h =>
      exact RecLocalType.LabelsValid.send (RecLocalType.labelsValid_substAt next index value h hv)
  | .recv _ _ next, index, value, h, hv => by
    cases h with
    | recv h =>
      exact RecLocalType.LabelsValid.recv (RecLocalType.labelsValid_substAt next index value h hv)
  | .select _ branches, index, value, h, hv => by
    cases h with
    | select hne h =>
      refine RecLocalType.LabelsValid.select ?_
        (RecLocalType.Branches.labelsValid_substAt branches index value h hv)
      cases branches with
      | nil => exact absurd rfl hne
      | cons _ _ _ => exact fun h => by simp [RecLocalType.Branches.substAt] at h
  | .branch _ branches, index, value, h, hv => by
    cases h with
    | branch hne h =>
      refine RecLocalType.LabelsValid.branch ?_
        (RecLocalType.Branches.labelsValid_substAt branches index value h hv)
      cases branches with
      | nil => exact absurd rfl hne
      | cons _ _ _ => exact fun h => by simp [RecLocalType.Branches.substAt] at h
  | .mu body, index, value, h, hv => by
    cases h with
    | mu h =>
      exact RecLocalType.LabelsValid.mu (RecLocalType.labelsValid_substAt body (index + 1)
        (value.liftAt 0) h (RecLocalType.labelsValid_liftAt value 0 hv))
  | .var other, index, value, _, hv => by
    simp only [RecLocalType.substAt]
    split
    · exact RecLocalType.LabelsValid.var
    · split
      · exact hv
      · exact RecLocalType.LabelsValid.var

/-- Substitution in a branch list preserves label validity. -/
private theorem RecLocalType.Branches.labelsValid_substAt {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (index : Nat) (value : RecLocalType P S L),
      branches.LabelsValid → value.LabelsValid → (branches.substAt index value).LabelsValid
  | .nil, _, _, h, _ => h
  | .cons _ head tail, index, value, h, hv => by
    cases h with
    | cons hl hh ht =>
      exact RecLocalType.Branches.LabelsValid.cons
        (by rw [RecLocalType.Branches.labels_substAt]; exact hl)
        (RecLocalType.labelsValid_substAt head index value hh hv)
        (RecLocalType.Branches.labelsValid_substAt tail index value ht hv)
end

/-- Unfolding preserves label validity. -/
theorem RecLocalType.labelsValid_unfold {P S L : Type} {T : RecLocalType P S L}
    (hl : T.LabelsValid) : T.unfold.LabelsValid := by
  cases T with
  | mu body =>
    cases hl with
    | mu h => exact RecLocalType.labelsValid_substAt body 0 (.mu body) h (.mu h)
  | _ => exact hl

/-- The head normal form of a closed type is closed. -/
theorem RecLocalType.closed_hnf {P S L : Type} {T : RecLocalType P S L} (hc : T.Closed) :
    T.hnf.Closed := by
  unfold RecLocalType.hnf
  generalize T.leadingMus = n
  induction n generalizing T with
  | zero => exact hc
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (RecLocalType.closed_unfold hc)

/-- The head normal form of a closed guarded type is guarded. -/
theorem RecLocalType.guarded_hnf {P S L : Type} {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) : T.hnf.Guarded := by
  unfold RecLocalType.hnf
  generalize T.leadingMus = n
  induction n generalizing T with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (RecLocalType.closed_unfold hc) (RecLocalType.guarded_unfold hc hg)

/-- The leading binder chain of a type does not end in a variable. -/
private def RecLocalType.HeadOk {P S L : Type} : RecLocalType P S L → Prop
  | .mu body => body.HeadOk
  | .var _ => False
  | _ => True

/-- A type closed and guarded under `bound` binders has no variable at the end of its leading
binder chain. -/
private theorem RecLocalType.headOk_of_closedAt {P S L : Type} :
    ∀ (G : RecLocalType P S L) (bound : Nat), G.closedAt bound = true →
      G.guardedAt bound = true → G.HeadOk
  | .end, _, _, _ => trivial
  | .send _ _ _, _, _, _ => trivial
  | .recv _ _ _, _, _, _ => trivial
  | .select _ _, _, _, _ => trivial
  | .branch _ _, _, _, _ => trivial
  | .mu body, bound, hc, hg => RecLocalType.headOk_of_closedAt body (bound + 1) hc hg
  | .var _, _, hc, hg => by
    simp only [RecLocalType.closedAt, RecLocalType.guardedAt, decide_eq_true_eq] at hc hg
    omega

/-- Substitution keeps the leading binder chain and its non-variable end. -/
private theorem RecLocalType.headOk_substAt {P S L : Type} :
    ∀ (G : RecLocalType P S L) (index : Nat) (value : RecLocalType P S L), G.HeadOk →
      (G.substAt index value).HeadOk ∧ (G.substAt index value).leadingMus = G.leadingMus
  | .end, _, _, _ => ⟨trivial, rfl⟩
  | .send _ _ _, _, _, _ => ⟨trivial, rfl⟩
  | .recv _ _ _, _, _, _ => ⟨trivial, rfl⟩
  | .select _ _, _, _, _ => ⟨trivial, rfl⟩
  | .branch _ _, _, _, _ => ⟨trivial, rfl⟩
  | .mu body, index, value, h => by
    obtain ⟨h1, h2⟩ := RecLocalType.headOk_substAt body (index + 1) (value.liftAt 0) h
    exact ⟨h1, by
      change (body.substAt (index + 1) (value.liftAt 0)).leadingMus + 1 = body.leadingMus + 1
      rw [h2]⟩
  | .var _, _, _, h => h.elim

/-- Unfolding along the leading binder chain reaches a head with no leading binder. -/
private theorem RecLocalType.headOk_iterate {P S L : Type} :
    ∀ (n : Nat) (G : RecLocalType P S L), G.HeadOk → G.leadingMus = n →
      (RecLocalType.unfold^[n] G).HeadOk ∧ (RecLocalType.unfold^[n] G).leadingMus = 0
  | 0, _, h, hn => ⟨h, hn⟩
  | n + 1, G, h, hn => by
    cases G with
    | mu body =>
      rw [Function.iterate_succ_apply]
      obtain ⟨h1, h2⟩ := RecLocalType.headOk_substAt body 0 (.mu body) h
      have h1' : (RecLocalType.mu body).unfold.HeadOk := h1
      have h2' : (RecLocalType.mu body).unfold.leadingMus = body.leadingMus := h2
      exact RecLocalType.headOk_iterate n _ h1' (by
        rw [h2']
        simpa [RecLocalType.leadingMus] using hn)
    | _ => simp [RecLocalType.leadingMus] at hn

/-- The head normal form of a closed guarded type has no variable or leading binder. -/
private theorem RecLocalType.hnf_headOk {P S L : Type} {G : RecLocalType P S L}
    (hc : G.Closed) (hg : G.Guarded) : G.hnf.HeadOk ∧ G.hnf.leadingMus = 0 :=
  RecLocalType.headOk_iterate _ G (RecLocalType.headOk_of_closedAt G 0 hc hg) rfl

/-- The head normal form of a closed guarded type is not a binder. -/
theorem RecLocalType.hnf_ne_mu {P S L : Type} {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) (body : RecLocalType P S L) : T.hnf ≠ .mu body := by
  intro h
  have := (RecLocalType.hnf_headOk hc hg).2
  rw [h] at this
  simp [RecLocalType.leadingMus] at this

/-- The head normal form of a closed guarded type is not a variable. -/
theorem RecLocalType.hnf_ne_var {P S L : Type} {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) (index : Nat) : T.hnf ≠ .var index := by
  intro h
  have := (RecLocalType.hnf_headOk hc hg).1
  rw [h] at this
  exact this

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

/-- Strong bisimilarity of the observation system `obsLTS` on recursive local types. On
closed, guarded, label-valid types this is equality of the regular trees they denote, with
choices compared as label-indexed families (`treeEq_iff_head`). On other terms it is only
this observation relation: a repeated label is observed at its first entry, and free
variables and unguarded binders such as `mu t. t` have no observations, so they are all
related to each other. -/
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

/-- A label found by `lookup` is among the labels. -/
private theorem RecLocalType.Branches.mem_labels_of_lookup {P S L : Type} [DecidableEq L] :
    ∀ (branches : RecLocalType.Branches P S L) (label : L) (next : RecLocalType P S L),
      branches.lookup label = some next → label ∈ branches.labels
  | .nil, _, _, h => by simp [RecLocalType.Branches.lookup] at h
  | .cons entryLabel _ tail, label, next, h => by
    rw [RecLocalType.Branches.labels_cons]
    by_cases hl : label = entryLabel
    · exact List.mem_cons.2 (Or.inl hl)
    · have h' : tail.lookup label = some next := by
        simpa [RecLocalType.Branches.lookup, hl] using h
      exact List.mem_cons.2
        (Or.inr (RecLocalType.Branches.mem_labels_of_lookup tail label next h'))

/-- Every label has a continuation found by `lookup`. -/
private theorem RecLocalType.Branches.lookup_of_mem_labels {P S L : Type} [DecidableEq L] :
    ∀ (branches : RecLocalType.Branches P S L) (label : L), label ∈ branches.labels →
      ∃ next, branches.lookup label = some next
  | .nil, _, h => by simp [RecLocalType.Branches.labels, RecLocalType.Branches.entries] at h
  | .cons entryLabel head tail, label, h => by
    rw [RecLocalType.Branches.labels_cons] at h
    by_cases hl : label = entryLabel
    · exact ⟨head, by simp [RecLocalType.Branches.lookup, hl]⟩
    · obtain ⟨next, hn⟩ := RecLocalType.Branches.lookup_of_mem_labels tail label
        ((List.mem_cons.1 h).resolve_left hl)
      exact ⟨next, by simpa [RecLocalType.Branches.lookup, hl] using hn⟩

/-- Head correspondence is monotone in the relation on continuations. -/
private theorem RecLocalType.HeadMatch.mono {P S L : Type} [DecidableEq L]
    {R R' : RecLocalType P S L → RecLocalType P S L → Prop} (hRR : ∀ T T', R T T' → R' T T')
    {T T' : RecLocalType P S L} (h : RecLocalType.HeadMatch R T T') :
    RecLocalType.HeadMatch R' T T' := by
  cases h with
  | done => exact .done
  | send h => exact .send (hRR _ _ h)
  | recv h => exact .recv (hRR _ _ h)
  | select hl hc =>
    exact .select hl fun label next next' h1 h2 => hRR _ _ (hc label next next' h1 h2)
  | branch hl hc =>
    exact .branch hl fun label next next' h1 h2 => hRR _ _ (hc label next next' h1 h2)

/-- Head correspondence for the converse relation. -/
private theorem RecLocalType.HeadMatch.flip {P S L : Type} [DecidableEq L]
    {R : RecLocalType P S L → RecLocalType P S L → Prop} {T T' : RecLocalType P S L}
    (h : RecLocalType.HeadMatch R T T') : RecLocalType.HeadMatch (fun a b => R b a) T' T := by
  cases h with
  | done => exact .done
  | send h => exact .send h
  | recv h => exact .recv h
  | select hl hc =>
    exact .select (fun label => (hl label).symm)
      fun label next next' h1 h2 => hc label next' next h2 h1
  | branch hl hc =>
    exact .branch (fun label => (hl label).symm)
      fun label next next' h1 h2 => hc label next' next h2 h1

/-- Matching heads let every observation of the first type be answered by the second. -/
private theorem RecLocalType.headMatch_forward {P S L : Type} [DecidableEq L]
    {R : RecLocalType P S L → RecLocalType P S L → Prop} {T T' : RecLocalType P S L}
    (hr : R T T') (hm : RecLocalType.HeadMatch R T.hnf T'.hnf) :
    ∀ obs T₁, RecLocalType.ObsEdge T obs T₁ →
      ∃ T₂, RecLocalType.ObsEdge T' obs T₂ ∧ R T₁ T₂ := by
  intro obs T₁ htr
  cases htr with
  | done h1 =>
    rw [h1] at hm
    generalize h2 : T'.hnf = x at hm
    cases hm with
    | done => exact ⟨T', .done h2, hr⟩
  | send h1 =>
    rw [h1] at hm
    generalize h2 : T'.hnf = x at hm
    cases hm with
    | send h => exact ⟨_, .send h2, h⟩
  | recv h1 =>
    rw [h1] at hm
    generalize h2 : T'.hnf = x at hm
    cases hm with
    | recv h => exact ⟨_, .recv h2, h⟩
  | selectHead h1 =>
    rw [h1] at hm
    generalize h2 : T'.hnf = x at hm
    cases hm with
    | select _ _ => exact ⟨T', .selectHead h2, hr⟩
  | branchHead h1 =>
    rw [h1] at hm
    generalize h2 : T'.hnf = x at hm
    cases hm with
    | branch _ _ => exact ⟨T', .branchHead h2, hr⟩
  | select h1 hl =>
    rw [h1] at hm
    generalize h2 : T'.hnf = x at hm
    cases hm with
    | select hlab hcont =>
      obtain ⟨next', hn⟩ := RecLocalType.Branches.lookup_of_mem_labels _ _
        ((hlab _).1 (RecLocalType.Branches.mem_labels_of_lookup _ _ _ hl))
      exact ⟨next', .select h2 hn, hcont _ _ _ hl hn⟩
  | branch h1 hl =>
    rw [h1] at hm
    generalize h2 : T'.hnf = x at hm
    cases hm with
    | branch hlab hcont =>
      obtain ⟨next', hn⟩ := RecLocalType.Branches.lookup_of_mem_labels _ _
        ((hlab _).1 (RecLocalType.Branches.mem_labels_of_lookup _ _ _ hl))
      exact ⟨next', .branch h2 hn, hcont _ _ _ hl hn⟩

/-- A relation whose pairs have matching heads is a bisimulation of the observation system. -/
private theorem RecLocalType.isBisimulation_of_headMatch {P S L : Type} [DecidableEq L]
    {R : RecLocalType P S L → RecLocalType P S L → Prop}
    (hR : ∀ T T', R T T' → RecLocalType.HeadMatch R T.hnf T'.hnf) :
    _root_.Cslib.LTS.IsBisimulation RecLocalType.obsLTS RecLocalType.obsLTS R := by
  intro T T' hr obs
  exact ⟨RecLocalType.headMatch_forward hr (hR T T' hr) obs,
    fun T₂ htr => by
      obtain ⟨T₁, h1, h2⟩ := RecLocalType.headMatch_forward (R := fun a b => R b a) hr
        (RecLocalType.HeadMatch.flip (hR T T' hr)) obs T₂ htr
      exact ⟨T₁, h1, h2⟩⟩

/-- Types with the same head normal form are tree-equal. -/
private theorem RecLocalType.treeEq_of_hnf_eq {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} (h : T.hnf = T'.hnf) : T.TreeEq T' := by
  refine ⟨fun a b => a.hnf = b.hnf, h, ?_⟩
  have fwd : ∀ (a b : RecLocalType P S L), a.hnf = b.hnf → ∀ obs a',
      RecLocalType.ObsEdge a obs a' →
        ∃ b', RecLocalType.ObsEdge b obs b' ∧ a'.hnf = b'.hnf := by
    intro a b hab obs a' htr
    cases htr with
    | done h1 => exact ⟨b, .done (hab ▸ h1), hab⟩
    | send h1 => exact ⟨a', .send (hab ▸ h1), rfl⟩
    | recv h1 => exact ⟨a', .recv (hab ▸ h1), rfl⟩
    | selectHead h1 => exact ⟨b, .selectHead (hab ▸ h1), hab⟩
    | branchHead h1 => exact ⟨b, .branchHead (hab ▸ h1), hab⟩
    | select h1 hl => exact ⟨a', .select (hab ▸ h1) hl, rfl⟩
    | branch h1 hl => exact ⟨a', .branch (hab ▸ h1) hl, rfl⟩
  intro a b hab obs
  exact ⟨fwd a b hab obs, fun b' htr => by
    obtain ⟨a', h1, h2⟩ := fwd b a hab.symm obs b' htr
    exact ⟨a', h1, h2.symm⟩⟩

/-- The head normal form of a closed guarded local type is a completion, a send, a receive,
a select or a branch. -/
private theorem RecLocalType.hnf_cases {P S L : Type} {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) :
    T.hnf = .end ∨ (∃ peer payload next, T.hnf = .send peer payload next) ∨
      (∃ peer payload next, T.hnf = .recv peer payload next) ∨
      (∃ peer branches, T.hnf = .select peer branches) ∨
      ∃ peer branches, T.hnf = .branch peer branches := by
  have h1 := RecLocalType.hnf_ne_mu hc hg
  have h2 := RecLocalType.hnf_ne_var hc hg
  generalize T.hnf = x at h1 h2 ⊢
  cases x with
  | «end» => exact Or.inl rfl
  | send p u n => exact Or.inr (Or.inl ⟨p, u, n, rfl⟩)
  | recv p u n => exact Or.inr (Or.inr (Or.inl ⟨p, u, n, rfl⟩))
  | select p b => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, b, rfl⟩)))
  | branch p b => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, b, rfl⟩)))
  | mu body => exact absurd rfl (h1 body)
  | var i => exact absurd rfl (h2 i)

/-- Regular-tree equality is reflexive. -/
theorem RecLocalType.TreeEq.refl {P S L : Type} [DecidableEq L] (T : RecLocalType P S L) :
    T.TreeEq T := by
  exact _root_.Cslib.LTS.HomBisimilarity.refl T

/-- Regular-tree equality is symmetric. -/
theorem RecLocalType.TreeEq.symm {P S L : Type} [DecidableEq L] {T T' : RecLocalType P S L}
    (h : T.TreeEq T') : T'.TreeEq T := by
  exact _root_.Cslib.LTS.Bisimilarity.symm h

/-- Regular-tree equality is transitive. -/
theorem RecLocalType.TreeEq.trans {P S L : Type} [DecidableEq L]
    {T T' T'' : RecLocalType P S L} (h : T.TreeEq T') (h' : T'.TreeEq T'') :
    T.TreeEq T'' := by
  exact _root_.Cslib.LTS.Bisimilarity.trans h h'

/-- Regular-tree equality is an equivalence relation. -/
theorem RecLocalType.treeEq_equivalence {P S L : Type} [DecidableEq L] :
    Equivalence (RecLocalType.TreeEq (P := P) (S := S) (L := L)) := by
  exact ⟨RecLocalType.TreeEq.refl, RecLocalType.TreeEq.symm, RecLocalType.TreeEq.trans⟩

/-- Coinduction: a relation whose related types have matching head normal forms is contained
in regular-tree equality. -/
theorem RecLocalType.TreeEq.coind {P S L : Type} [DecidableEq L]
    {R : RecLocalType P S L → RecLocalType P S L → Prop}
    (hR : ∀ T T', R T T' → RecLocalType.HeadMatch R T.hnf T'.hnf)
    {T T' : RecLocalType P S L} (h : R T T') : T.TreeEq T' := by
  exact ⟨R, h, RecLocalType.isBisimulation_of_headMatch hR⟩

/-- On closed guarded types, regular-tree equality is exactly head correspondence with
tree-equal continuations. -/
theorem RecLocalType.treeEq_iff_head {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} (hc : T.Closed) (hg : T.Guarded) (hc' : T'.Closed)
    (hg' : T'.Guarded) :
    T.TreeEq T' ↔ RecLocalType.HeadMatch RecLocalType.TreeEq T.hnf T'.hnf := by
  constructor
  · intro h
    have fwd : ∀ obs T₁, RecLocalType.ObsEdge T obs T₁ →
        ∃ T₂, RecLocalType.ObsEdge T' obs T₂ ∧ T₁.TreeEq T₂ :=
      fun obs T₁ htr => _root_.Cslib.LTS.Bisimilarity.follow_fst h htr
    have bwd : ∀ obs T₂, RecLocalType.ObsEdge T' obs T₂ →
        ∃ T₁, RecLocalType.ObsEdge T obs T₁ ∧ T₁.TreeEq T₂ :=
      fun obs T₂ htr => _root_.Cslib.LTS.Bisimilarity.follow_snd h htr
    have hT' := RecLocalType.hnf_cases hc' hg'
    rcases RecLocalType.hnf_cases hc hg with
      hT | ⟨p, u, n, hT⟩ | ⟨p, u, n, hT⟩ | ⟨p, b, hT⟩ | ⟨p, b, hT⟩
    · rcases hT' with hT' | ⟨p', u', n', hT'⟩ | ⟨p', u', n', hT'⟩ | ⟨p', b', hT'⟩ | ⟨p', b', hT'⟩
      · rw [hT, hT']
        exact .done
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.done hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.done hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.done hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.done hT)
        cases htr
        simp_all
    · rcases hT' with hT' | ⟨p', u', n', hT'⟩ | ⟨p', u', n', hT'⟩ | ⟨p', b', hT'⟩ | ⟨p', b', hT'⟩
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.send hT)
        cases htr
        simp_all
      · obtain ⟨n₂, htr, hn⟩ := fwd _ _ (.send hT)
        cases htr with
        | send h2 =>
          rw [hT'] at h2
          simp only [RecLocalType.send.injEq] at h2
          obtain ⟨rfl, rfl, rfl⟩ := h2
          rw [hT, hT']
          exact .send hn
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.send hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.send hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.send hT)
        cases htr
        simp_all
    · rcases hT' with hT' | ⟨p', u', n', hT'⟩ | ⟨p', u', n', hT'⟩ | ⟨p', b', hT'⟩ | ⟨p', b', hT'⟩
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.recv hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.recv hT)
        cases htr
        simp_all
      · obtain ⟨n₂, htr, hn⟩ := fwd _ _ (.recv hT)
        cases htr with
        | recv h2 =>
          rw [hT'] at h2
          simp only [RecLocalType.recv.injEq] at h2
          obtain ⟨rfl, rfl, rfl⟩ := h2
          rw [hT, hT']
          exact .recv hn
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.recv hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.recv hT)
        cases htr
        simp_all
    · rcases hT' with hT' | ⟨p', u', n', hT'⟩ | ⟨p', u', n', hT'⟩ | ⟨p', b', hT'⟩ | ⟨p', b', hT'⟩
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.selectHead hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.selectHead hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.selectHead hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.selectHead hT)
        cases htr with
        | selectHead h2 =>
          rw [hT'] at h2
          simp only [RecLocalType.select.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          rw [hT, hT']
          refine .select (fun label => ⟨fun hl => ?_, fun hl => ?_⟩)
            fun label next next' h1 h2 => ?_
          · obtain ⟨next, hn⟩ := RecLocalType.Branches.lookup_of_mem_labels _ _ hl
            obtain ⟨_, htr, _⟩ := fwd _ _ (.select hT hn)
            cases htr with
            | select h3 h4 =>
              rw [hT'] at h3
              simp only [RecLocalType.select.injEq] at h3
              obtain ⟨-, rfl⟩ := h3
              exact RecLocalType.Branches.mem_labels_of_lookup _ _ _ h4
          · obtain ⟨next', hn⟩ := RecLocalType.Branches.lookup_of_mem_labels _ _ hl
            obtain ⟨_, htr, _⟩ := bwd _ _ (.select hT' hn)
            cases htr with
            | select h3 h4 =>
              rw [hT] at h3
              simp only [RecLocalType.select.injEq] at h3
              obtain ⟨-, rfl⟩ := h3
              exact RecLocalType.Branches.mem_labels_of_lookup _ _ _ h4
          · obtain ⟨_, htr, hn⟩ := fwd _ _ (.select hT h1)
            cases htr with
            | select h3 h4 =>
              rw [hT'] at h3
              simp only [RecLocalType.select.injEq] at h3
              obtain ⟨-, rfl⟩ := h3
              rw [h2] at h4
              cases h4
              exact hn
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.selectHead hT)
        cases htr
        simp_all
    · rcases hT' with hT' | ⟨p', u', n', hT'⟩ | ⟨p', u', n', hT'⟩ | ⟨p', b', hT'⟩ | ⟨p', b', hT'⟩
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.branchHead hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.branchHead hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.branchHead hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.branchHead hT)
        cases htr
        simp_all
      · obtain ⟨_, htr, _⟩ := fwd _ _ (.branchHead hT)
        cases htr with
        | branchHead h2 =>
          rw [hT'] at h2
          simp only [RecLocalType.branch.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          rw [hT, hT']
          refine .branch (fun label => ⟨fun hl => ?_, fun hl => ?_⟩)
            fun label next next' h1 h2 => ?_
          · obtain ⟨next, hn⟩ := RecLocalType.Branches.lookup_of_mem_labels _ _ hl
            obtain ⟨_, htr, _⟩ := fwd _ _ (.branch hT hn)
            cases htr with
            | branch h3 h4 =>
              rw [hT'] at h3
              simp only [RecLocalType.branch.injEq] at h3
              obtain ⟨-, rfl⟩ := h3
              exact RecLocalType.Branches.mem_labels_of_lookup _ _ _ h4
          · obtain ⟨next', hn⟩ := RecLocalType.Branches.lookup_of_mem_labels _ _ hl
            obtain ⟨_, htr, _⟩ := bwd _ _ (.branch hT' hn)
            cases htr with
            | branch h3 h4 =>
              rw [hT] at h3
              simp only [RecLocalType.branch.injEq] at h3
              obtain ⟨-, rfl⟩ := h3
              exact RecLocalType.Branches.mem_labels_of_lookup _ _ _ h4
          · obtain ⟨_, htr, hn⟩ := fwd _ _ (.branch hT h1)
            cases htr with
            | branch h3 h4 =>
              rw [hT'] at h3
              simp only [RecLocalType.branch.injEq] at h3
              obtain ⟨-, rfl⟩ := h3
              rw [h2] at h4
              cases h4
              exact hn
  · intro hm
    refine ⟨fun a b => (a = T ∧ b = T') ∨ a.TreeEq b, Or.inl ⟨rfl, rfl⟩, ?_⟩
    have hm' : RecLocalType.HeadMatch (fun a b => (a = T ∧ b = T') ∨ a.TreeEq b) T.hnf T'.hnf :=
      RecLocalType.HeadMatch.mono (fun _ _ h => Or.inr h) hm
    intro a b hab obs
    rcases hab with ⟨rfl, rfl⟩ | hab
    · exact ⟨RecLocalType.headMatch_forward (Or.inl ⟨rfl, rfl⟩) hm' obs, fun b' htr => by
        obtain ⟨a', h1, h2⟩ := RecLocalType.headMatch_forward
          (R := fun x y => (y = a ∧ x = b) ∨ y.TreeEq x) (Or.inl ⟨rfl, rfl⟩)
          (RecLocalType.HeadMatch.flip hm') obs b' htr
        exact ⟨a', h1, h2⟩⟩
    · exact ⟨fun a' htr => by
        obtain ⟨b', h1, h2⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hab htr
        exact ⟨b', h1, Or.inr h2⟩, fun b' htr => by
        obtain ⟨a', h1, h2⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd hab htr
        exact ⟨a', h1, Or.inr h2⟩⟩

/-- Folding and unfolding denote the same tree. -/
theorem RecLocalType.treeEq_unfold {P S L : Type} [DecidableEq L] {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) : T.TreeEq T.unfold := by
  cases T with
  | mu body =>
    apply RecLocalType.treeEq_of_hnf_eq
    obtain ⟨-, h2⟩ := RecLocalType.headOk_substAt body 0 (.mu body)
      (RecLocalType.headOk_of_closedAt (.mu body) 0 hc hg)
    have h2' : (RecLocalType.mu body).unfold.leadingMus = body.leadingMus := h2
    unfold RecLocalType.hnf
    rw [h2']
    exact Function.iterate_succ_apply _ _ _
  | _ => exact RecLocalType.TreeEq.refl _

/-- A closed guarded type and its head normal form denote the same tree. -/
theorem RecLocalType.treeEq_hnf {P S L : Type} [DecidableEq L] {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) : T.TreeEq T.hnf := by
  apply RecLocalType.treeEq_of_hnf_eq
  change T.hnf = RecLocalType.unfold^[T.hnf.leadingMus] T.hnf
  rw [(RecLocalType.hnf_headOk hc hg).2]
  rfl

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

mutual
/-- Simultaneous substitution of closed types for the free indices (index `depth + j` becomes
`env[j]`); bound indices below `depth` are kept. -/
private def RecLocalType.substEnv {P S L : Type} :
    Nat → List (RecLocalType P S L) → RecLocalType P S L → RecLocalType P S L
  | _, _, .end => .end
  | depth, env, .send peer payload next =>
    .send peer payload (RecLocalType.substEnv depth env next)
  | depth, env, .recv peer payload next =>
    .recv peer payload (RecLocalType.substEnv depth env next)
  | depth, env, .select peer branches =>
    .select peer (RecLocalType.Branches.substEnv depth env branches)
  | depth, env, .branch peer branches =>
    .branch peer (RecLocalType.Branches.substEnv depth env branches)
  | depth, env, .mu body => .mu (RecLocalType.substEnv (depth + 1) env body)
  | depth, env, .var index =>
    if index < depth then .var index else env.getD (index - depth) (.var index)

/-- Simultaneous substitution in every continuation of a branch list. -/
private def RecLocalType.Branches.substEnv {P S L : Type} :
    Nat → List (RecLocalType P S L) → RecLocalType.Branches P S L →
      RecLocalType.Branches P S L
  | _, _, .nil => .nil
  | depth, env, .cons label head tail =>
    .cons label (RecLocalType.substEnv depth env head)
      (RecLocalType.Branches.substEnv depth env tail)
end

mutual
/-- The closed types denoted by the positions of a type in pre-order, under the closed types
`env` of the enclosing binders (innermost first); they mirror `rawNodes`. -/
private def RecLocalType.closures {P S L : Type} :
    List (RecLocalType P S L) → RecLocalType P S L → List (RecLocalType P S L)
  | _, .end => [.end]
  | env, .send peer payload next =>
    .send peer payload (RecLocalType.substEnv 0 env next) ::
      RecLocalType.closures env next
  | env, .recv peer payload next =>
    .recv peer payload (RecLocalType.substEnv 0 env next) ::
      RecLocalType.closures env next
  | env, .select peer branches =>
    .select peer (RecLocalType.Branches.substEnv 0 env branches) ::
      RecLocalType.Branches.closures env branches
  | env, .branch peer branches =>
    .branch peer (RecLocalType.Branches.substEnv 0 env branches) ::
      RecLocalType.Branches.closures env branches
  | env, .mu body =>
    .mu (RecLocalType.substEnv 1 env body) ::
      RecLocalType.closures (.mu (RecLocalType.substEnv 1 env body) :: env) body
  | env, .var index => [env.getD index (.var index)]

/-- The closed types denoted by the positions of the continuations of a branch list. -/
private def RecLocalType.Branches.closures {P S L : Type} :
    List (RecLocalType P S L) → RecLocalType.Branches P S L → List (RecLocalType P S L)
  | _, .nil => []
  | env, .cons _ head tail =>
    RecLocalType.closures env head ++ RecLocalType.Branches.closures env tail
end

mutual
/-- One closure per position. -/
private theorem RecLocalType.length_closures {P S L : Type} :
    ∀ (env : List (RecLocalType P S L)) (G : RecLocalType P S L),
      (RecLocalType.closures env G).length = G.nodeCount
  | _, .end => rfl
  | env, .send _ _ next => by
    simp [RecLocalType.closures, RecLocalType.nodeCount, RecLocalType.length_closures env next]
  | env, .recv _ _ next => by
    simp [RecLocalType.closures, RecLocalType.nodeCount, RecLocalType.length_closures env next]
  | env, .select _ branches => by
    simp [RecLocalType.closures, RecLocalType.nodeCount,
      RecLocalType.Branches.length_closures env branches]
  | env, .branch _ branches => by
    simp [RecLocalType.closures, RecLocalType.nodeCount,
      RecLocalType.Branches.length_closures env branches]
  | env, .mu body => by
    simp [RecLocalType.closures, RecLocalType.nodeCount, RecLocalType.length_closures _ body]
  | _, .var _ => rfl

/-- One closure per position of a branch list. -/
private theorem RecLocalType.Branches.length_closures {P S L : Type} :
    ∀ (env : List (RecLocalType P S L)) (branches : RecLocalType.Branches P S L),
      (RecLocalType.Branches.closures env branches).length = branches.nodeCount
  | _, .nil => rfl
  | env, .cons _ head tail => by
    simp [RecLocalType.Branches.closures, RecLocalType.Branches.nodeCount,
      RecLocalType.length_closures env head, RecLocalType.Branches.length_closures env tail]
end

mutual
/-- One raw node per position. -/
private theorem RecLocalType.length_rawNodes {P S L : Type} :
    ∀ (binders : List Nat) (start : Nat) (G : RecLocalType P S L),
      (G.rawNodes binders start).length = G.nodeCount
  | _, _, .end => rfl
  | binders, start, .send _ _ next => by
    simp [RecLocalType.rawNodes, RecLocalType.nodeCount,
      RecLocalType.length_rawNodes binders _ next]
  | binders, start, .recv _ _ next => by
    simp [RecLocalType.rawNodes, RecLocalType.nodeCount,
      RecLocalType.length_rawNodes binders _ next]
  | binders, start, .select _ branches => by
    simp [RecLocalType.rawNodes, RecLocalType.nodeCount,
      RecLocalType.Branches.length_rawNodes binders _ branches]
  | binders, start, .branch _ branches => by
    simp [RecLocalType.rawNodes, RecLocalType.nodeCount,
      RecLocalType.Branches.length_rawNodes binders _ branches]
  | binders, start, .mu body => by
    simp [RecLocalType.rawNodes, RecLocalType.nodeCount,
      RecLocalType.length_rawNodes _ _ body]
  | _, _, .var _ => rfl

/-- One raw node per position of a branch list. -/
private theorem RecLocalType.Branches.length_rawNodes {P S L : Type} :
    ∀ (binders : List Nat) (start : Nat) (branches : RecLocalType.Branches P S L),
      (branches.rawNodes binders start).length = branches.nodeCount
  | _, _, .nil => rfl
  | binders, start, .cons _ head tail => by
    simp [RecLocalType.Branches.rawNodes, RecLocalType.Branches.nodeCount,
      RecLocalType.length_rawNodes binders start head,
      RecLocalType.Branches.length_rawNodes binders _ tail]
end

/-- The first closure is the substituted type itself. -/
private theorem RecLocalType.closures_head {P S L : Type} (env : List (RecLocalType P S L))
    (G : RecLocalType P S L) :
    (RecLocalType.closures env G)[0]? = some (RecLocalType.substEnv 0 env G) := by
  cases G <;> simp [RecLocalType.closures, RecLocalType.substEnv]

/-- A branch list has at most as many entries as positions. -/
private theorem RecLocalType.Branches.length_entries_le {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L), branches.entries.length ≤ branches.nodeCount
  | .nil => le_rfl
  | .cons _ head tail => by
    have h1 := RecLocalType.Branches.length_entries_le tail
    have h2 := head.nodeCount_pos
    simp only [RecLocalType.Branches.entries, RecLocalType.Branches.nodeCount,
      List.length_cons]
    omega

mutual
/-- Substitution of closed types closes the free indices. -/
private theorem RecLocalType.closedAt_substEnv {P S L : Type} :
    ∀ (G : RecLocalType P S L) (depth : Nat) (env : List (RecLocalType P S L)),
      G.closedAt (depth + env.length) = true → (∀ w ∈ env, w.closedAt 0 = true) →
        (RecLocalType.substEnv depth env G).closedAt depth = true
  | .end, _, _, _, _ => rfl
  | .send _ _ next, depth, env, hc, he =>
    RecLocalType.closedAt_substEnv next depth env hc he
  | .recv _ _ next, depth, env, hc, he =>
    RecLocalType.closedAt_substEnv next depth env hc he
  | .select _ branches, depth, env, hc, he =>
    RecLocalType.Branches.closedAt_substEnv branches depth env hc he
  | .branch _ branches, depth, env, hc, he =>
    RecLocalType.Branches.closedAt_substEnv branches depth env hc he
  | .mu body, depth, env, hc, he =>
    RecLocalType.closedAt_substEnv body (depth + 1) env (by
      have : depth + 1 + env.length = depth + env.length + 1 := by omega
      rw [this]
      exact hc) he
  | .var index, depth, env, hc, he => by
    simp only [RecLocalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecLocalType.substEnv]
    by_cases h1 : index < depth
    · simp only [h1, ↓reduceIte, RecLocalType.closedAt, decide_eq_true_eq]
    · simp only [h1, ↓reduceIte]
      have h2 : index - depth < env.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      exact RecLocalType.closedAt_mono _ 0 depth (Nat.zero_le _)
        (he _ (List.getElem_mem h2))

/-- Substitution of closed types in a branch list. -/
private theorem RecLocalType.Branches.closedAt_substEnv {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (depth : Nat) (env : List (RecLocalType P S L)),
      branches.closedAt (depth + env.length) = true → (∀ w ∈ env, w.closedAt 0 = true) →
        (RecLocalType.Branches.substEnv depth env branches).closedAt depth = true
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, depth, env, hc, he => by
    simp only [RecLocalType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecLocalType.Branches.substEnv, RecLocalType.Branches.closedAt,
      Bool.and_eq_true]
    exact ⟨RecLocalType.closedAt_substEnv head depth env hc.1 he,
      RecLocalType.Branches.closedAt_substEnv tail depth env hc.2 he⟩
end

mutual
/-- Substitution of closed types guarded at every count preserves guardedness. -/
private theorem RecLocalType.guardedAt_substEnv {P S L : Type} :
    ∀ (G : RecLocalType P S L) (depth entered : Nat) (env : List (RecLocalType P S L)),
      G.guardedAt entered = true → G.closedAt (depth + env.length) = true →
        (∀ w ∈ env, ∀ m, w.guardedAt m = true) →
          (RecLocalType.substEnv depth env G).guardedAt entered = true
  | .end, _, _, _, _, _, _ => rfl
  | .send _ _ next, depth, _, env, hg, hc, he =>
    RecLocalType.guardedAt_substEnv next depth 0 env hg hc he
  | .recv _ _ next, depth, _, env, hg, hc, he =>
    RecLocalType.guardedAt_substEnv next depth 0 env hg hc he
  | .select _ branches, depth, _, env, hg, hc, he =>
    RecLocalType.Branches.guardedAt_substEnv branches depth env hg hc he
  | .branch _ branches, depth, _, env, hg, hc, he =>
    RecLocalType.Branches.guardedAt_substEnv branches depth env hg hc he
  | .mu body, depth, entered, env, hg, hc, he =>
    RecLocalType.guardedAt_substEnv body (depth + 1) (entered + 1) env hg (by
      have : depth + 1 + env.length = depth + env.length + 1 := by omega
      rw [this]
      exact hc) he
  | .var index, depth, entered, env, hg, hc, he => by
    simp only [RecLocalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecLocalType.substEnv]
    by_cases h1 : index < depth
    · simp only [h1, ↓reduceIte]
      exact hg
    · simp only [h1, ↓reduceIte]
      have h2 : index - depth < env.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      exact he _ (List.getElem_mem h2) entered

/-- Substitution in a branch list preserves guardedness. -/
private theorem RecLocalType.Branches.guardedAt_substEnv {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (depth : Nat) (env : List (RecLocalType P S L)),
      branches.guardedAt = true → branches.closedAt (depth + env.length) = true →
        (∀ w ∈ env, ∀ m, w.guardedAt m = true) →
          (RecLocalType.Branches.substEnv depth env branches).guardedAt = true
  | .nil, _, _, _, _, _ => rfl
  | .cons _ head tail, depth, env, hg, hc, he => by
    simp only [RecLocalType.Branches.guardedAt, RecLocalType.Branches.closedAt,
      Bool.and_eq_true] at hg hc
    simp only [RecLocalType.Branches.substEnv, RecLocalType.Branches.guardedAt,
      Bool.and_eq_true]
    exact ⟨RecLocalType.guardedAt_substEnv head depth 0 env hg.1 hc.1 he,
      RecLocalType.Branches.guardedAt_substEnv tail depth env hg.2 hc.2 he⟩
end

mutual
/-- Substitution does not change a type with no free index at or above `index`. -/
private theorem RecLocalType.substAt_of_closedAt {P S L : Type} :
    ∀ (G : RecLocalType P S L) (bound index : Nat) (value : RecLocalType P S L),
      G.closedAt bound = true → bound ≤ index → G.substAt index value = G
  | .end, _, _, _, _, _ => rfl
  | .send _ _ next, bound, index, value, hc, h => by
    simp only [RecLocalType.substAt, RecLocalType.substAt_of_closedAt next bound index value hc h]
  | .recv _ _ next, bound, index, value, hc, h => by
    simp only [RecLocalType.substAt, RecLocalType.substAt_of_closedAt next bound index value hc h]
  | .select _ branches, bound, index, value, hc, h => by
    simp only [RecLocalType.substAt,
      RecLocalType.Branches.substAt_of_closedAt branches bound index value hc h]
  | .branch _ branches, bound, index, value, hc, h => by
    simp only [RecLocalType.substAt,
      RecLocalType.Branches.substAt_of_closedAt branches bound index value hc h]
  | .mu body, bound, index, value, hc, h => by
    simp only [RecLocalType.substAt,
      RecLocalType.substAt_of_closedAt body (bound + 1) (index + 1) _ hc (by omega)]
  | .var other, bound, index, value, hc, h => by
    simp only [RecLocalType.closedAt, decide_eq_true_eq] at hc
    have h1 : other < index := by omega
    simp only [RecLocalType.substAt, h1, ↓reduceIte]

/-- Substitution does not change a closed branch list. -/
private theorem RecLocalType.Branches.substAt_of_closedAt {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (bound index : Nat) (value : RecLocalType P S L),
      branches.closedAt bound = true → bound ≤ index → branches.substAt index value = branches
  | .nil, _, _, _, _, _ => rfl
  | .cons _ head tail, bound, index, value, hc, h => by
    simp only [RecLocalType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecLocalType.Branches.substAt,
      RecLocalType.substAt_of_closedAt head bound index value hc.1 h,
      RecLocalType.Branches.substAt_of_closedAt tail bound index value hc.2 h]
end

mutual
/-- Substituting for the innermost free index after a simultaneous substitution of the outer
ones is the simultaneous substitution of all of them. -/
private theorem RecLocalType.substAt_substEnv {P S L : Type} :
    ∀ (G : RecLocalType P S L) (depth : Nat) (value : RecLocalType P S L)
      (env : List (RecLocalType P S L)),
      G.closedAt (depth + 1 + env.length) = true → value.closedAt 0 = true →
        (∀ w ∈ env, w.closedAt 0 = true) →
          (RecLocalType.substEnv (depth + 1) env G).substAt depth value =
            RecLocalType.substEnv depth (value :: env) G
  | .end, _, _, _, _, _, _ => rfl
  | .send _ _ next, depth, value, env, hc, hv, he => by
    simp only [RecLocalType.substEnv, RecLocalType.substAt,
      RecLocalType.substAt_substEnv next depth value env hc hv he]
  | .recv _ _ next, depth, value, env, hc, hv, he => by
    simp only [RecLocalType.substEnv, RecLocalType.substAt,
      RecLocalType.substAt_substEnv next depth value env hc hv he]
  | .select _ branches, depth, value, env, hc, hv, he => by
    simp only [RecLocalType.substEnv, RecLocalType.substAt,
      RecLocalType.Branches.substAt_substEnv branches depth value env hc hv he]
  | .branch _ branches, depth, value, env, hc, hv, he => by
    simp only [RecLocalType.substEnv, RecLocalType.substAt,
      RecLocalType.Branches.substAt_substEnv branches depth value env hc hv he]
  | .mu body, depth, value, env, hc, hv, he => by
    simp only [RecLocalType.substEnv, RecLocalType.substAt,
      RecLocalType.liftAt_of_closedAt value 0 0 le_rfl hv]
    rw [RecLocalType.substAt_substEnv body (depth + 1) value env (by
      have : depth + 1 + 1 + env.length = depth + 1 + env.length + 1 := by omega
      rw [this]
      exact hc) hv he]
  | .var index, depth, value, env, hc, hv, he => by
    simp only [RecLocalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecLocalType.substEnv]
    by_cases h1 : index < depth
    · have h2 : index < depth + 1 := by omega
      simp only [h2, h1, ↓reduceIte, RecLocalType.substAt]
    · by_cases h2 : index = depth
      · subst h2
        simp [RecLocalType.substAt]
      · have h3 : ¬ index < depth + 1 := by omega
        have h4 : index - (depth + 1) < env.length := by omega
        have h5 : index - depth = index - (depth + 1) + 1 := by omega
        simp only [h3, h1, ↓reduceIte, h5]
        rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4,
          Option.getD_some]
        exact RecLocalType.substAt_of_closedAt _ 0 depth value
          (he _ (List.getElem_mem h4)) (Nat.zero_le _)

/-- The same composition for a branch list. -/
private theorem RecLocalType.Branches.substAt_substEnv {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (depth : Nat) (value : RecLocalType P S L)
      (env : List (RecLocalType P S L)),
      branches.closedAt (depth + 1 + env.length) = true → value.closedAt 0 = true →
        (∀ w ∈ env, w.closedAt 0 = true) →
          (RecLocalType.Branches.substEnv (depth + 1) env branches).substAt depth value =
            RecLocalType.Branches.substEnv depth (value :: env) branches
  | .nil, _, _, _, _, _, _ => rfl
  | .cons _ head tail, depth, value, env, hc, hv, he => by
    simp only [RecLocalType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecLocalType.Branches.substEnv, RecLocalType.Branches.substAt,
      RecLocalType.substAt_substEnv head depth value env hc.1 hv he,
      RecLocalType.Branches.substAt_substEnv tail depth value env hc.2 hv he]
end

mutual
/-- Substituting an empty environment does not change a type with no free index. -/
private theorem RecLocalType.substEnv_nil {P S L : Type} :
    ∀ (G : RecLocalType P S L) (depth : Nat), G.closedAt depth = true →
      RecLocalType.substEnv depth [] G = G
  | .end, _, _ => rfl
  | .send _ _ next, depth, hc => by
    simp only [RecLocalType.substEnv, RecLocalType.substEnv_nil next depth hc]
  | .recv _ _ next, depth, hc => by
    simp only [RecLocalType.substEnv, RecLocalType.substEnv_nil next depth hc]
  | .select _ branches, depth, hc => by
    simp only [RecLocalType.substEnv, RecLocalType.Branches.substEnv_nil branches depth hc]
  | .branch _ branches, depth, hc => by
    simp only [RecLocalType.substEnv, RecLocalType.Branches.substEnv_nil branches depth hc]
  | .mu body, depth, hc => by
    simp only [RecLocalType.substEnv, RecLocalType.substEnv_nil body (depth + 1) hc]
  | .var index, depth, hc => by
    simp only [RecLocalType.closedAt, decide_eq_true_eq] at hc
    simp only [RecLocalType.substEnv, hc, ↓reduceIte]

/-- Substituting an empty environment in a branch list. -/
private theorem RecLocalType.Branches.substEnv_nil {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (depth : Nat), branches.closedAt depth = true →
      RecLocalType.Branches.substEnv depth [] branches = branches
  | .nil, _, _ => rfl
  | .cons _ head tail, depth, hc => by
    simp only [RecLocalType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecLocalType.Branches.substEnv, RecLocalType.substEnv_nil head depth hc.1,
      RecLocalType.Branches.substEnv_nil tail depth hc.2]
end

/-- Continuations of a closure branch list against the labelled successor positions of a raw
choice node, entry by entry. -/
private def RecLocalType.BranchCorr {P S L : Type} (cl : List (RecLocalType P S L)) :
    RecLocalType.Branches P S L → List (L × Nat) → Prop
  | .nil, [] => True
  | .cons label head tail, (label', target) :: rest =>
    label = label' ∧ cl[target]? = some head ∧ RecLocalType.BranchCorr cl tail rest
  | _, _ => False

/-- The meaning of one raw node against the closure list: the closure at the position is closed
and guarded, and the node's successors carry the closures of its continuations. -/
private def RecLocalType.NodeOk {P S L : Type} (raw : List (RecLocalType.Node P S L Nat))
    (cl : List (RecLocalType P S L)) (position : Nat) : Prop :=
  ∃ c, cl[position]? = some c ∧ c.Closed ∧ c.Guarded ∧
    match raw[position]? with
    | some .end => c = .end
    | some (.send peer payload target) =>
      ∃ c', cl[target]? = some c' ∧ c = .send peer payload c'
    | some (.recv peer payload target) =>
      ∃ c', cl[target]? = some c' ∧ c = .recv peer payload c'
    | some (.select peer targets) =>
      ∃ branches, c = .select peer branches ∧
        RecLocalType.BranchCorr cl branches targets ∧ targets.length < raw.length
    | some (.branch peer targets) =>
      ∃ branches, c = .branch peer branches ∧
        RecLocalType.BranchCorr cl branches targets ∧ targets.length < raw.length
    | some (.alias target) =>
      ∃ c', cl[target]? = some c' ∧
        ((∃ body, c = .mu body ∧ target = position + 1 ∧ c' = c.unfold) ∨
          (c' = c ∧ target < position))
    | none => False

/-- The labelled successor positions of a branch list are one per entry. -/
private theorem RecLocalType.length_branchTargets {P S L : Type} :
    ∀ (start : Nat) (entries : List (L × RecLocalType P S L)),
      (RecLocalType.branchTargets start entries).length = entries.length
  | _, [] => rfl
  | start, (_, head) :: rest => by
    simp [RecLocalType.branchTargets, RecLocalType.length_branchTargets _ rest]

/-- The closure of a type under a closed guarded environment is closed and guarded. -/
private theorem RecLocalType.substEnv_closed_guarded {P S L : Type} (G : RecLocalType P S L)
    (env : List (RecLocalType P S L)) (entered : Nat) (he : ∀ w ∈ env, w.Closed ∧ w.Guarded)
    (hc : G.closedAt env.length = true) (hg : G.guardedAt entered = true) :
    (RecLocalType.substEnv 0 env G).Closed ∧ (RecLocalType.substEnv 0 env G).Guarded := by
  have hc' : G.closedAt (0 + env.length) = true := by rw [Nat.zero_add]; exact hc
  exact ⟨RecLocalType.closedAt_substEnv G 0 env hc' fun w hw => (he w hw).1,
    RecLocalType.guardedAt_substEnv G 0 0 env
      (RecLocalType.guardedAt_mono G 0 entered (Nat.zero_le _) hg) hc'
      fun w hw m => RecLocalType.guardedAt_of_closedAt w 0 (he w hw).1 (he w hw).2 m⟩

mutual
/-- Every position of a type laid out at `start` satisfies `NodeOk`, given the binder
positions and their closures. -/
private theorem RecLocalType.nodeOk_segment {P S L : Type}
    (raw : List (RecLocalType.Node P S L Nat)) (cl : List (RecLocalType P S L)) :
    ∀ (G : RecLocalType P S L) (binders : List Nat) (start entered : Nat)
      (env : List (RecLocalType P S L)),
      binders.length = env.length →
      (∀ j (hj : j < binders.length), binders[j] < start ∧ cl[binders[j]]? = env[j]?) →
      (∀ w ∈ env, w.Closed ∧ w.Guarded) →
      G.closedAt env.length = true → G.guardedAt entered = true →
      (∀ k < G.nodeCount, raw[start + k]? = (G.rawNodes binders start)[k]? ∧
        cl[start + k]? = (RecLocalType.closures env G)[k]?) →
      ∀ k < G.nodeCount, RecLocalType.NodeOk raw cl (start + k)
  | .end, binders, start, entered, env, _, _, he, hc, hg, hseg => by
    intro k hk
    have hk0 : k = 0 := by simp [RecLocalType.nodeCount] at hk; omega
    subst hk0
    obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecLocalType.nodeCount])
    simp only [RecLocalType.rawNodes, RecLocalType.closures, List.getElem?_cons_zero] at hr hcl
    unfold RecLocalType.NodeOk
    rw [hr]
    exact ⟨_, hcl, rfl, rfl, rfl⟩
  | .send peer payload next, binders, start, entered, env, hlen, hbind, he, hc, hg,
      hseg => by
    intro k hk
    rcases k with _ | k
    · obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecLocalType.nodeCount])
      obtain ⟨-, hcl1⟩ := hseg 1 (by
        have := next.nodeCount_pos
        simp [RecLocalType.nodeCount]
        omega)
      simp only [RecLocalType.rawNodes, RecLocalType.closures, List.getElem?_cons_zero]
        at hr hcl
      simp only [RecLocalType.closures, List.getElem?_cons_succ,
        RecLocalType.closures_head] at hcl1
      have hcg := RecLocalType.substEnv_closed_guarded
        (.send peer payload next) env entered he hc hg
      unfold RecLocalType.NodeOk
      rw [hr]
      exact ⟨_, hcl, hcg.1, hcg.2, _, hcl1, rfl⟩
    · have hk' : k < next.nodeCount := by simp [RecLocalType.nodeCount] at hk; omega
      have := RecLocalType.nodeOk_segment raw cl next binders (start + 1) 0 env hlen
        (fun j hj => ⟨by have := (hbind j hj).1; omega, (hbind j hj).2⟩) he hc hg
        (fun k' hk' => by
          obtain ⟨h1, h2⟩ := hseg (k' + 1) (by simp [RecLocalType.nodeCount]; omega)
          simp only [RecLocalType.rawNodes, RecLocalType.closures,
            List.getElem?_cons_succ] at h1 h2
          rw [show start + 1 + k' = start + (k' + 1) by omega]
          exact ⟨h1, h2⟩) k hk'
      rwa [show start + 1 + k = start + (k + 1) by omega] at this
  | .recv peer payload next, binders, start, entered, env, hlen, hbind, he, hc, hg,
      hseg => by
    intro k hk
    rcases k with _ | k
    · obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecLocalType.nodeCount])
      obtain ⟨-, hcl1⟩ := hseg 1 (by
        have := next.nodeCount_pos
        simp [RecLocalType.nodeCount]
        omega)
      simp only [RecLocalType.rawNodes, RecLocalType.closures, List.getElem?_cons_zero]
        at hr hcl
      simp only [RecLocalType.closures, List.getElem?_cons_succ,
        RecLocalType.closures_head] at hcl1
      have hcg := RecLocalType.substEnv_closed_guarded
        (.recv peer payload next) env entered he hc hg
      unfold RecLocalType.NodeOk
      rw [hr]
      exact ⟨_, hcl, hcg.1, hcg.2, _, hcl1, rfl⟩
    · have hk' : k < next.nodeCount := by simp [RecLocalType.nodeCount] at hk; omega
      have := RecLocalType.nodeOk_segment raw cl next binders (start + 1) 0 env hlen
        (fun j hj => ⟨by have := (hbind j hj).1; omega, (hbind j hj).2⟩) he hc hg
        (fun k' hk' => by
          obtain ⟨h1, h2⟩ := hseg (k' + 1) (by simp [RecLocalType.nodeCount]; omega)
          simp only [RecLocalType.rawNodes, RecLocalType.closures,
            List.getElem?_cons_succ] at h1 h2
          rw [show start + 1 + k' = start + (k' + 1) by omega]
          exact ⟨h1, h2⟩) k hk'
      rwa [show start + 1 + k = start + (k + 1) by omega] at this
  | .select peer branches, binders, start, entered, env, hlen, hbind, he, hc, hg,
      hseg => by
    have hb := RecLocalType.Branches.nodeOk_segment raw cl branches binders (start + 1) env hlen
      (fun j hj => ⟨by have := (hbind j hj).1; omega, (hbind j hj).2⟩) he hc hg
      (fun k' hk' => by
        obtain ⟨h1, h2⟩ := hseg (k' + 1) (by simp [RecLocalType.nodeCount]; omega)
        simp only [RecLocalType.rawNodes, RecLocalType.closures,
          List.getElem?_cons_succ] at h1 h2
        rw [show start + 1 + k' = start + (k' + 1) by omega]
        exact ⟨h1, h2⟩)
    intro k hk
    rcases k with _ | k
    · obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecLocalType.nodeCount])
      simp only [RecLocalType.rawNodes, RecLocalType.closures, List.getElem?_cons_zero]
        at hr hcl
      have hcg := RecLocalType.substEnv_closed_guarded
        (.select peer branches) env entered he hc hg
      have hlast := (hseg branches.nodeCount (by simp [RecLocalType.nodeCount])).1
      have hlen' : start + branches.nodeCount < raw.length := by
        by_contra hcon
        rw [List.getElem?_eq_none (by omega)] at hlast
        have : branches.nodeCount < (RecLocalType.rawNodes binders start
            (.select peer branches)).length := by
          rw [RecLocalType.length_rawNodes]
          simp [RecLocalType.nodeCount]
        rw [List.getElem?_eq_getElem this] at hlast
        cases hlast
      unfold RecLocalType.NodeOk
      rw [hr]
      refine ⟨_, hcl, hcg.1, hcg.2, _, rfl, hb.2, ?_⟩
      rw [RecLocalType.length_branchTargets]
      have := RecLocalType.Branches.length_entries_le branches
      omega
    · have hk' : k < branches.nodeCount := by simp [RecLocalType.nodeCount] at hk; omega
      have := hb.1 k hk'
      rwa [show start + 1 + k = start + (k + 1) by omega] at this
  | .branch peer branches, binders, start, entered, env, hlen, hbind, he, hc, hg,
      hseg => by
    have hb := RecLocalType.Branches.nodeOk_segment raw cl branches binders (start + 1) env hlen
      (fun j hj => ⟨by have := (hbind j hj).1; omega, (hbind j hj).2⟩) he hc hg
      (fun k' hk' => by
        obtain ⟨h1, h2⟩ := hseg (k' + 1) (by simp [RecLocalType.nodeCount]; omega)
        simp only [RecLocalType.rawNodes, RecLocalType.closures,
          List.getElem?_cons_succ] at h1 h2
        rw [show start + 1 + k' = start + (k' + 1) by omega]
        exact ⟨h1, h2⟩)
    intro k hk
    rcases k with _ | k
    · obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecLocalType.nodeCount])
      simp only [RecLocalType.rawNodes, RecLocalType.closures, List.getElem?_cons_zero]
        at hr hcl
      have hcg := RecLocalType.substEnv_closed_guarded
        (.branch peer branches) env entered he hc hg
      have hlast := (hseg branches.nodeCount (by simp [RecLocalType.nodeCount])).1
      have hlen' : start + branches.nodeCount < raw.length := by
        by_contra hcon
        rw [List.getElem?_eq_none (by omega)] at hlast
        have : branches.nodeCount < (RecLocalType.rawNodes binders start
            (.branch peer branches)).length := by
          rw [RecLocalType.length_rawNodes]
          simp [RecLocalType.nodeCount]
        rw [List.getElem?_eq_getElem this] at hlast
        cases hlast
      unfold RecLocalType.NodeOk
      rw [hr]
      refine ⟨_, hcl, hcg.1, hcg.2, _, rfl, hb.2, ?_⟩
      rw [RecLocalType.length_branchTargets]
      have := RecLocalType.Branches.length_entries_le branches
      omega
    · have hk' : k < branches.nodeCount := by simp [RecLocalType.nodeCount] at hk; omega
      have := hb.1 k hk'
      rwa [show start + 1 + k = start + (k + 1) by omega] at this
  | .mu body, binders, start, entered, env, hlen, hbind, he, hc, hg, hseg => by
    obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecLocalType.nodeCount])
    simp only [RecLocalType.rawNodes, RecLocalType.closures, List.getElem?_cons_zero]
      at hr hcl
    have hcg := RecLocalType.substEnv_closed_guarded (.mu body) env entered he hc hg
    have hcg' : (RecLocalType.mu (RecLocalType.substEnv 1 env body)).Closed ∧
        (RecLocalType.mu (RecLocalType.substEnv 1 env body)).Guarded := hcg
    have he' : ∀ w ∈ (RecLocalType.mu (RecLocalType.substEnv 1 env body) :: env),
        w.Closed ∧ w.Guarded := by
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hcg'
      · exact he w hw
    intro k hk
    rcases k with _ | k
    · obtain ⟨-, hcl1⟩ := hseg 1 (by
        have := body.nodeCount_pos
        simp [RecLocalType.nodeCount]
        omega)
      simp only [RecLocalType.closures, List.getElem?_cons_succ,
        RecLocalType.closures_head] at hcl1
      have hcomp := RecLocalType.substAt_substEnv body 0
        (.mu (RecLocalType.substEnv 1 env body)) env
        (by rw [Nat.zero_add, Nat.add_comm]; exact hc) hcg'.1 fun w hw => (he w hw).1
      unfold RecLocalType.NodeOk
      rw [hr]
      exact ⟨_, hcl, hcg'.1, hcg'.2, _, hcl1,
        Or.inl ⟨_, rfl, rfl, hcomp.symm⟩⟩
    · have hk' : k < body.nodeCount := by simp [RecLocalType.nodeCount] at hk; omega
      have := RecLocalType.nodeOk_segment raw cl body (start :: binders) (start + 1)
        (entered + 1) (.mu (RecLocalType.substEnv 1 env body) :: env)
        (by simp [hlen])
        (fun j hj => by
          rcases j with _ | j
          · exact ⟨by simp, by simpa using hcl⟩
          · have hj' : j < binders.length := by simpa using hj
            obtain ⟨h1, h2⟩ := hbind j hj'
            exact ⟨by simp; omega, by simpa using h2⟩)
        he' (by rw [List.length_cons]; exact hc) hg
        (fun k' hk' => by
          obtain ⟨h1, h2⟩ := hseg (k' + 1) (by simp [RecLocalType.nodeCount]; omega)
          simp only [RecLocalType.rawNodes, RecLocalType.closures,
            List.getElem?_cons_succ] at h1 h2
          rw [show start + 1 + k' = start + (k' + 1) by omega]
          exact ⟨h1, h2⟩) k hk'
      rwa [show start + 1 + k = start + (k + 1) by omega] at this
  | .var index, binders, start, entered, env, hlen, hbind, he, hc, _, hseg => by
    intro k hk
    have hk0 : k = 0 := by simp [RecLocalType.nodeCount] at hk; omega
    subst hk0
    obtain ⟨hr, hcl⟩ := hseg 0 (by simp [RecLocalType.nodeCount])
    simp only [RecLocalType.rawNodes, RecLocalType.closures, List.getElem?_cons_zero] at hr hcl
    simp only [RecLocalType.closedAt, decide_eq_true_eq] at hc
    have hi : index < binders.length := by omega
    obtain ⟨hlt, hbc⟩ := hbind index hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at hcl
    rw [List.getElem?_eq_getElem hc] at hbc
    unfold RecLocalType.NodeOk
    rw [hr]
    exact ⟨_, hcl, (he _ (List.getElem_mem hc)).1, (he _ (List.getElem_mem hc)).2, _, hbc,
      Or.inr ⟨rfl, hlt⟩⟩

/-- Every position of a branch list laid out at `start` satisfies `NodeOk`, and the closures of
its entries correspond to their start positions. -/
private theorem RecLocalType.Branches.nodeOk_segment {P S L : Type}
    (raw : List (RecLocalType.Node P S L Nat)) (cl : List (RecLocalType P S L)) :
    ∀ (branches : RecLocalType.Branches P S L) (binders : List Nat) (start : Nat)
      (env : List (RecLocalType P S L)),
      binders.length = env.length →
      (∀ j (hj : j < binders.length), binders[j] < start ∧ cl[binders[j]]? = env[j]?) →
      (∀ w ∈ env, w.Closed ∧ w.Guarded) →
      branches.closedAt env.length = true → branches.guardedAt = true →
      (∀ k < branches.nodeCount, raw[start + k]? = (branches.rawNodes binders start)[k]? ∧
        cl[start + k]? = (RecLocalType.Branches.closures env branches)[k]?) →
      (∀ k < branches.nodeCount, RecLocalType.NodeOk raw cl (start + k)) ∧
        RecLocalType.BranchCorr cl (RecLocalType.Branches.substEnv 0 env branches)
          (RecLocalType.branchTargets start branches.entries)
  | .nil, _, _, _, _, _, _, _, _, _ => ⟨fun k hk => by
      simp [RecLocalType.Branches.nodeCount] at hk, trivial⟩
  | .cons label head tail, binders, start, env, hlen, hbind, he, hc, hg, hseg => by
    simp only [RecLocalType.Branches.closedAt, RecLocalType.Branches.guardedAt,
      Bool.and_eq_true] at hc hg
    have hpos := head.nodeCount_pos
    have hhead := RecLocalType.nodeOk_segment raw cl head binders start 0 env hlen hbind he
      hc.1 hg.1 (fun k hk => by
        obtain ⟨h1, h2⟩ := hseg k (by simp [RecLocalType.Branches.nodeCount]; omega)
        simp only [RecLocalType.Branches.rawNodes, RecLocalType.Branches.closures] at h1 h2
        rw [List.getElem?_append_left (by rw [RecLocalType.length_rawNodes]; exact hk)] at h1
        rw [List.getElem?_append_left (by rw [RecLocalType.length_closures]; exact hk)] at h2
        exact ⟨h1, h2⟩)
    have htail := RecLocalType.Branches.nodeOk_segment raw cl tail binders
      (start + head.nodeCount) env hlen
      (fun j hj => ⟨by have := (hbind j hj).1; omega, (hbind j hj).2⟩) he hc.2 hg.2
      (fun k hk => by
        obtain ⟨h1, h2⟩ := hseg (head.nodeCount + k)
          (by simp [RecLocalType.Branches.nodeCount]; omega)
        simp only [RecLocalType.Branches.rawNodes, RecLocalType.Branches.closures] at h1 h2
        rw [List.getElem?_append_right (by rw [RecLocalType.length_rawNodes]; omega),
          RecLocalType.length_rawNodes] at h1
        rw [List.getElem?_append_right (by rw [RecLocalType.length_closures]; omega),
          RecLocalType.length_closures] at h2
        rw [show start + head.nodeCount + k = start + (head.nodeCount + k) by omega]
        simpa using And.intro h1 h2)
    refine ⟨fun k hk => ?_, ?_⟩
    · by_cases hk' : k < head.nodeCount
      · exact hhead k hk'
      · have := htail.1 (k - head.nodeCount) (by
          simp [RecLocalType.Branches.nodeCount] at hk
          omega)
        rwa [show start + head.nodeCount + (k - head.nodeCount) = start + k by omega] at this
    · obtain ⟨-, h2⟩ := hseg 0 (by simp [RecLocalType.Branches.nodeCount]; omega)
      simp only [RecLocalType.Branches.closures, Nat.add_zero] at h2
      rw [List.getElem?_append_left (by rw [RecLocalType.length_closures]; exact hpos),
        RecLocalType.closures_head] at h2
      exact ⟨rfl, h2, htail.2⟩
end

/-- A type with no leading binder is its own head normal form. -/
private theorem RecLocalType.hnf_of_leadingMus_eq_zero {P S L : Type} {G : RecLocalType P S L}
    (h : G.leadingMus = 0) : G.hnf = G := by
  unfold RecLocalType.hnf
  rw [h]
  rfl

/-- Unfolding a binder whose chain ends in a head keeps the head normal form. -/
private theorem RecLocalType.hnf_unfold_of_headOk {P S L : Type} (body : RecLocalType P S L)
    (h : (RecLocalType.mu body).HeadOk) :
    (RecLocalType.mu body).unfold.hnf = (RecLocalType.mu body).hnf := by
  obtain ⟨-, h2⟩ := RecLocalType.headOk_substAt body 0 (.mu body) h
  have h2' : (RecLocalType.mu body).unfold.leadingMus = body.leadingMus := h2
  unfold RecLocalType.hnf
  rw [h2']
  exact (Function.iterate_succ_apply _ _ _).symm

/-- The closure list entries match their labelled successors (`lookup` direction). -/
private theorem RecLocalType.BranchCorr.lookup {P S L : Type} [DecidableEq L]
    {cl : List (RecLocalType P S L)} :
    ∀ (branches : RecLocalType.Branches P S L) (targets : List (L × Nat)) (label : L)
      (next : RecLocalType P S L), RecLocalType.BranchCorr cl branches targets →
      branches.lookup label = some next →
        ∃ target, labelLookup label targets = some target ∧ cl[target]? = some next
  | .nil, _, _, _, _, h => by simp [RecLocalType.Branches.lookup] at h
  | .cons _ _ _, [], _, _, hb, _ => hb.elim
  | .cons entryLabel head tail, (label', target) :: rest, label, next, hb, h => by
    obtain ⟨rfl, h1, h2⟩ := hb
    by_cases hl : label = entryLabel
    · simp only [RecLocalType.Branches.lookup, hl, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨target, by simp [labelLookup, hl], h1⟩
    · simp only [RecLocalType.Branches.lookup, hl, ↓reduceIte] at h
      obtain ⟨t, ht1, ht2⟩ := RecLocalType.BranchCorr.lookup tail rest label next h2 h
      exact ⟨t, by simp [labelLookup, hl, ht1], ht2⟩

/-- The closure list entries match their labelled successors (`labelLookup` direction). -/
private theorem RecLocalType.BranchCorr.labelLookup {P S L : Type} [DecidableEq L]
    {cl : List (RecLocalType P S L)} :
    ∀ (branches : RecLocalType.Branches P S L) (targets : List (L × Nat)) (label : L)
      (target : Nat), RecLocalType.BranchCorr cl branches targets →
      labelLookup label targets = some target →
        ∃ next, branches.lookup label = some next ∧ cl[target]? = some next
  | _, [], _, _, _, h => by simp [Cslib.SessionTypes.labelLookup] at h
  | .nil, _ :: _, _, _, hb, _ => hb.elim
  | .cons entryLabel head tail, (label', target') :: rest, label, target, hb, h => by
    obtain ⟨rfl, h1, h2⟩ := hb
    by_cases hl : label = entryLabel
    · simp only [Cslib.SessionTypes.labelLookup, hl, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨head, by simp [RecLocalType.Branches.lookup, hl], h1⟩
    · simp only [Cslib.SessionTypes.labelLookup, hl, ↓reduceIte] at h
      obtain ⟨x, hx1, hx2⟩ := RecLocalType.BranchCorr.labelLookup tail rest label target h2 h
      exact ⟨x, by simp [RecLocalType.Branches.lookup, hl, hx1], hx2⟩

/-- Every position of the binding graph of a closed guarded type satisfies `NodeOk`. -/
private theorem RecLocalType.nodeOk_resolve {P S L : Type} {G : RecLocalType P S L}
    (hc : G.Closed) (hg : G.Guarded) :
    ∀ position < G.nodeCount,
      RecLocalType.NodeOk (G.rawNodes [] 0) (RecLocalType.closures [] G) position := by
  intro position hp
  have := RecLocalType.nodeOk_segment (G.rawNodes [] 0) (RecLocalType.closures [] G) G [] 0 0
    [] rfl (fun j hj => by simp at hj) (fun w hw => by simp at hw) hc hg
    (fun k _ => by simp) position hp
  simpa using this

/-- The root closure of a closed type is the type. -/
private theorem RecLocalType.closures_root {P S L : Type} {G : RecLocalType P S L}
    (hc : G.Closed) : (RecLocalType.closures [] G)[0]? = some G := by
  rw [RecLocalType.closures_head, RecLocalType.substEnv_nil G 0 hc]

/-- Measure for alias following: leading binders of the closure first, then the position. -/
private def RecLocalType.aliasMeasure {P S L : Type} (G : RecLocalType P S L)
    (position : Nat) : Nat :=
  ((RecLocalType.closures [] G)[position]?.getD .end).leadingMus * G.nodeCount + position

/-- Following aliases from any node of the binding graph of a closed guarded type reaches a
non-alias node whose closure is the head normal form of the node's closure. -/
private theorem RecLocalType.follow_resolve {P S L : Type} {G : RecLocalType P S L}
    (hc : G.Closed) (hg : G.Guarded) :
    ∀ (fuel : Nat) (position : Fin G.resolve.size),
      (Finset.univ.filter (fun other : Fin G.resolve.size =>
        G.aliasMeasure other.val < G.aliasMeasure position.val)).card < fuel →
      ∃ (target : Nat) (node : RecLocalType.Node P S L Nat) (c c' : RecLocalType P S L),
        (G.rawNodes [] 0)[target]? = some node ∧ (∀ t, node ≠ .alias t) ∧
        G.resolve.follow fuel position =
          some (node.map fun index => ⟨index % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩) ∧
        (RecLocalType.closures [] G)[position.val]? = some c ∧
        (RecLocalType.closures [] G)[target]? = some c' ∧ c.hnf = c' ∧
        RecLocalType.NodeOk (G.rawNodes [] 0) (RecLocalType.closures [] G) target
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, position, h => by
    have hok := RecLocalType.nodeOk_resolve hc hg position.val position.isLt
    have hok' := hok
    obtain ⟨c, hcl, hcc, hcg, hmatch⟩ := hok
    have hnode : G.resolve.node position = (((G.rawNodes [] 0)[position.val]?).getD .end).map
        fun index => ⟨index % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩ := rfl
    have hlen : (RecLocalType.closures [] G).length = G.nodeCount :=
      RecLocalType.length_closures [] G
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
        · have hhead := RecLocalType.headOk_of_closedAt (.mu body) 0 hcc hcg
          obtain ⟨-, h2⟩ := RecLocalType.headOk_substAt body 0 (.mu body) hhead
          have h2' : (RecLocalType.mu body).unfold.leadingMus = body.leadingMus := h2
          rw [h2']
          simp only [RecLocalType.leadingMus, Nat.add_mul, Nat.one_mul]
          omega
        · omega
      have hm1 : G.aliasMeasure target = c'.leadingMus * G.nodeCount + target := by
        simp [RecLocalType.aliasMeasure, hcl']
      have hm2 : G.aliasMeasure position.val = c.leadingMus * G.nodeCount + position.val := by
        simp [RecLocalType.aliasMeasure, hcl]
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
        RecLocalType.follow_resolve hc hg fuel ⟨target, htarget⟩
          (lt_of_lt_of_le hcard (Nat.lt_succ_iff.mp h))
      rw [hcl'] at h4
      cases h4
      refine ⟨t', node', c, d', h1, h2, ?_, hcl, h5, ?_, h7⟩
      · simp only [RecLocalType.Graph.follow]
        rw [hnode]
        simp only [Option.getD_some, RecLocalType.Node.map]
        convert h3 using 2
        · exact Fin.ext (Nat.mod_eq_of_lt htarget)
        · rfl
      · rcases hstep with ⟨body, rfl, rfl, rfl⟩ | ⟨rfl, _⟩
        · rw [← RecLocalType.hnf_unfold_of_headOk body
            (RecLocalType.headOk_of_closedAt (.mu body) 0 hcc hcg)]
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
        hcl, RecLocalType.hnf_of_leadingMus_eq_zero hzero, ?_⟩
      · simp only [RecLocalType.Graph.follow]
        rw [hnode]
        simp [RecLocalType.Node.map, hnodeAlias]
      · exact hok'

/-- A closure position is a node position. -/
private theorem RecLocalType.lt_of_closures {P S L : Type} {G : RecLocalType P S L}
    {position : Nat} {c : RecLocalType P S L}
    (h : (RecLocalType.closures [] G)[position]? = some c) : position < G.nodeCount := by
  rw [← RecLocalType.length_closures [] G]
  exact (List.getElem?_eq_some_iff.1 h).1

/-- The head of any node of the binding graph of a closed guarded type: a non-alias raw node
whose closure is the head normal form of the node's closure. -/
private theorem RecLocalType.head_resolve {P S L : Type} {G : RecLocalType P S L}
    (hc : G.Closed) (hg : G.Guarded) (position : Fin G.resolve.size) :
    ∃ (target : Nat) (node : RecLocalType.Node P S L Nat) (c c' : RecLocalType P S L),
      (G.rawNodes [] 0)[target]? = some node ∧ (∀ t, node ≠ .alias t) ∧
      G.resolve.head position =
        some (node.map fun index => ⟨index % G.nodeCount, Nat.mod_lt _ G.nodeCount_pos⟩) ∧
      (RecLocalType.closures [] G)[position.val]? = some c ∧
      (RecLocalType.closures [] G)[target]? = some c' ∧ c.hnf = c' ∧
      RecLocalType.NodeOk (G.rawNodes [] 0) (RecLocalType.closures [] G) target := by
  apply RecLocalType.follow_resolve hc hg
  refine lt_of_lt_of_le (Finset.card_lt_card ?_) (le_of_eq (Finset.card_univ.trans ?_))
  · exact Finset.filter_ssubset.2 ⟨position, Finset.mem_univ _, lt_irrefl _⟩
  · exact Fintype.card_fin _

/-- Adequacy of binding graphs: a closed guarded local type is bisimilar to the root of its
graph. -/
theorem RecLocalType.resolve_adequate {P S L : Type} [DecidableEq L] {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) :
    _root_.Cslib.LTS.Bisimilarity RecLocalType.obsLTS T.resolve.obsLTS T T.resolve.root := by
  refine ⟨fun t position => (RecLocalType.closures [] T)[position.val]? = some t,
    RecLocalType.closures_root hc, ?_⟩
  intro t position ht obs
  obtain ⟨target, node, c, c', hraw, hna, hhead, hcl, hcl', hhnf, hok⟩ :=
    RecLocalType.head_resolve hc hg position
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
      | _ => first | exact absurd rfl (hna _) | simp_all
    | send h1 =>
      rw [hhnf] at h1
      subst h1
      cases node with
      | send p u x =>
        obtain ⟨c₂, hc₂, h⟩ := hmatch
        simp only [RecLocalType.send.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, .send (by rw [hhead]; rfl),
          by simpa [Nat.mod_eq_of_lt (RecLocalType.lt_of_closures hc₂)] using hc₂⟩
      | _ => first | exact absurd rfl (hna _) | simp_all
    | recv h1 =>
      rw [hhnf] at h1
      subst h1
      cases node with
      | recv p u x =>
        obtain ⟨c₂, hc₂, h⟩ := hmatch
        simp only [RecLocalType.recv.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, .recv (by rw [hhead]; rfl),
          by simpa [Nat.mod_eq_of_lt (RecLocalType.lt_of_closures hc₂)] using hc₂⟩
      | _ => first | exact absurd rfl (hna _) | simp_all
    | selectHead h1 =>
      rw [hhnf] at h1
      subst h1
      cases node with
      | select p ts =>
        obtain ⟨_, h, _⟩ := hmatch
        simp only [RecLocalType.select.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨position, .selectHead (by rw [hhead]; rfl), ht⟩
      | _ => first | exact absurd rfl (hna _) | simp_all
    | branchHead h1 =>
      rw [hhnf] at h1
      subst h1
      cases node with
      | branch p ts =>
        obtain ⟨_, h, _⟩ := hmatch
        simp only [RecLocalType.branch.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨position, .branchHead (by rw [hhead]; rfl), ht⟩
      | _ => first | exact absurd rfl (hna _) | simp_all
    | select h1 hl =>
      rw [hhnf] at h1
      subst h1
      cases node with
      | select p ts =>
        obtain ⟨_, h, hcorr, -⟩ := hmatch
        simp only [RecLocalType.select.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨x, hx1, hx2⟩ := RecLocalType.BranchCorr.lookup _ ts _ _ hcorr hl
        refine ⟨⟨x % T.nodeCount, Nat.mod_lt _ T.nodeCount_pos⟩,
          .select (by rw [hhead]; rfl) ?_, ?_⟩
        · exact (labelLookup_map (fun index : Nat =>
            (⟨index % T.nodeCount, Nat.mod_lt _ T.nodeCount_pos⟩ : Fin T.resolve.size)) _ ts).trans
            (by rw [hx1]; rfl)
        · simpa [Nat.mod_eq_of_lt (RecLocalType.lt_of_closures hx2)] using hx2
      | _ => first | exact absurd rfl (hna _) | simp_all
    | branch h1 hl =>
      rw [hhnf] at h1
      subst h1
      cases node with
      | branch p ts =>
        obtain ⟨_, h, hcorr, -⟩ := hmatch
        simp only [RecLocalType.branch.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨x, hx1, hx2⟩ := RecLocalType.BranchCorr.lookup _ ts _ _ hcorr hl
        refine ⟨⟨x % T.nodeCount, Nat.mod_lt _ T.nodeCount_pos⟩,
          .branch (by rw [hhead]; rfl) ?_, ?_⟩
        · exact (labelLookup_map (fun index : Nat =>
            (⟨index % T.nodeCount, Nat.mod_lt _ T.nodeCount_pos⟩ : Fin T.resolve.size)) _ ts).trans
            (by rw [hx1]; rfl)
        · simpa [Nat.mod_eq_of_lt (RecLocalType.lt_of_closures hx2)] using hx2
      | _ => first | exact absurd rfl (hna _) | simp_all
  · intro q₁ htr
    cases htr with
    | done h1 =>
      rw [hhead] at h1
      cases node with
      | «end» =>
        have : c' = .end := hmatch
        exact ⟨t, .done (hhnf.trans this), ht⟩
      | _ => first | exact absurd rfl (hna _) | cases h1
    | send h1 =>
      rw [hhead] at h1
      cases node with
      | send p u x =>
        simp only [RecLocalType.Node.map, Option.some.injEq, RecLocalType.Node.send.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        obtain ⟨c₂, hc₂, h⟩ := hmatch
        exact ⟨c₂, .send (hhnf.trans h),
          by simpa [Nat.mod_eq_of_lt (RecLocalType.lt_of_closures hc₂)] using hc₂⟩
      | _ => first | exact absurd rfl (hna _) | cases h1
    | recv h1 =>
      rw [hhead] at h1
      cases node with
      | recv p u x =>
        simp only [RecLocalType.Node.map, Option.some.injEq, RecLocalType.Node.recv.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        obtain ⟨c₂, hc₂, h⟩ := hmatch
        exact ⟨c₂, .recv (hhnf.trans h),
          by simpa [Nat.mod_eq_of_lt (RecLocalType.lt_of_closures hc₂)] using hc₂⟩
      | _ => first | exact absurd rfl (hna _) | cases h1
    | selectHead h1 =>
      rw [hhead] at h1
      cases node with
      | select p ts =>
        simp only [RecLocalType.Node.map, Option.some.injEq,
          RecLocalType.Node.select.injEq] at h1
        obtain ⟨rfl, -⟩ := h1
        obtain ⟨bs, h, -, -⟩ := hmatch
        exact ⟨t, .selectHead (hhnf.trans h), ht⟩
      | _ => first | exact absurd rfl (hna _) | cases h1
    | branchHead h1 =>
      rw [hhead] at h1
      cases node with
      | branch p ts =>
        simp only [RecLocalType.Node.map, Option.some.injEq,
          RecLocalType.Node.branch.injEq] at h1
        obtain ⟨rfl, -⟩ := h1
        obtain ⟨bs, h, -, -⟩ := hmatch
        exact ⟨t, .branchHead (hhnf.trans h), ht⟩
      | _ => first | exact absurd rfl (hna _) | cases h1
    | select h1 hl =>
      rw [hhead] at h1
      cases node with
      | select p ts =>
        simp only [RecLocalType.Node.map, Option.some.injEq,
          RecLocalType.Node.select.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨bs, h, hcorr, -⟩ := hmatch
        have hl' := (labelLookup_map (fun index : Nat =>
          (⟨index % T.nodeCount, Nat.mod_lt _ T.nodeCount_pos⟩ : Fin T.resolve.size)) _
          ts).symm.trans hl
        obtain ⟨x, hx1, hx2⟩ := Option.map_eq_some_iff.1 hl'
        obtain ⟨y, hy1, hy2⟩ := RecLocalType.BranchCorr.labelLookup bs ts _ x hcorr hx1
        subst hx2
        exact ⟨y, .select (hhnf.trans h) hy1,
          by simpa [Nat.mod_eq_of_lt (RecLocalType.lt_of_closures hy2)] using hy2⟩
      | _ => first | exact absurd rfl (hna _) | cases h1
    | branch h1 hl =>
      rw [hhead] at h1
      cases node with
      | branch p ts =>
        simp only [RecLocalType.Node.map, Option.some.injEq,
          RecLocalType.Node.branch.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨bs, h, hcorr, -⟩ := hmatch
        have hl' := (labelLookup_map (fun index : Nat =>
          (⟨index % T.nodeCount, Nat.mod_lt _ T.nodeCount_pos⟩ : Fin T.resolve.size)) _
          ts).symm.trans hl
        obtain ⟨x, hx1, hx2⟩ := Option.map_eq_some_iff.1 hl'
        obtain ⟨y, hy1, hy2⟩ := RecLocalType.BranchCorr.labelLookup bs ts _ x hcorr hx1
        subst hx2
        exact ⟨y, .branch (hhnf.trans h) hy1,
          by simpa [Nat.mod_eq_of_lt (RecLocalType.lt_of_closures hy2)] using hy2⟩
      | _ => first | exact absurd rfl (hna _) | cases h1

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

/-- Decision procedure for `TreeEq` on closed guarded recursive local types
(`treeEqB_iff`); it checks neither closedness, guardedness nor label validity. -/
def RecLocalType.treeEqB {P S L : Type} [DecidableEq P] [DecidableEq S] [DecidableEq L]
    (T T' : RecLocalType P S L) : Bool :=
  let graph := T.resolve
  let graph' := T'.resolve
  graph.explore graph' (1 + graph.size * graph'.size * (graph.size + graph'.size + 1))
    [(graph.root, graph'.root)] []

/-- Following aliases never stops at an alias. -/
private theorem RecLocalType.Graph.follow_ne_alias {P S L : Type}
    (graph : RecLocalType.Graph P S L) :
    ∀ (fuel : Nat) (position target : Fin graph.size),
      graph.follow fuel position ≠ some (.alias target)
  | 0, _, _ => by simp [RecLocalType.Graph.follow]
  | fuel + 1, position, target => by
    simp only [RecLocalType.Graph.follow]
    cases h : graph.node position with
    | «alias» next => exact RecLocalType.Graph.follow_ne_alias graph fuel next target
    | _ => simp

/-- The possible results of a successful local head check. -/
private theorem RecLocalType.Graph.pairCheck_eq_some {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {graph graph' : RecLocalType.Graph P S L}
    {position : Fin graph.size} {position' : Fin graph'.size}
    {next : List (Fin graph.size × Fin graph'.size)}
    (h : graph.pairCheck graph' position position' = some next) :
    (graph.head position = none ∧ graph'.head position' = none ∧ next = []) ∨
    (graph.head position = some .end ∧ graph'.head position' = some .end ∧ next = []) ∨
    (∃ peer payload a b, graph.head position = some (.send peer payload a) ∧
      graph'.head position' = some (.send peer payload b) ∧ next = [(a, b)]) ∨
    (∃ peer payload a b, graph.head position = some (.recv peer payload a) ∧
      graph'.head position' = some (.recv peer payload b) ∧ next = [(a, b)]) ∨
    (∃ peer targets targets', graph.head position = some (.select peer targets) ∧
      graph'.head position' = some (.select peer targets') ∧
      sameLabels targets targets' = true ∧ next = labelPairs targets targets') ∨
    (∃ peer targets targets', graph.head position = some (.branch peer targets) ∧
      graph'.head position' = some (.branch peer targets') ∧
      sameLabels targets targets' = true ∧ next = labelPairs targets targets') := by
  unfold RecLocalType.Graph.pairCheck at h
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
          obtain ⟨rfl, rfl⟩ := hc
          exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, (Option.some.inj h).symm⟩))
        · cases h
      · split at h
        · rename_i hc
          obtain ⟨rfl, rfl⟩ := hc
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl,
            (Option.some.inj h).symm⟩)))
        · cases h
      · split at h
        · rename_i hc
          obtain ⟨rfl, hl⟩ := hc
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, hl,
            (Option.some.inj h).symm⟩))))
        · cases h
      · split at h
        · rename_i hc
          obtain ⟨rfl, hl⟩ := hc
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, hl,
            (Option.some.inj h).symm⟩))))
        · cases h

/-- A successful local head check answers every observation of the first node. -/
private theorem RecLocalType.Graph.pairCheck_forward {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {graph graph' : RecLocalType.Graph P S L}
    {position : Fin graph.size} {position' : Fin graph'.size}
    {next : List (Fin graph.size × Fin graph'.size)}
    (h : graph.pairCheck graph' position position' = some next) :
    ∀ obs a, graph.Edge position obs a → ∃ b, graph'.Edge position' obs b ∧
      ((a, b) ∈ next ∨ (a = position ∧ b = position')) := by
  intro obs a htr
  rcases RecLocalType.Graph.pairCheck_eq_some h with
    ⟨h1, -, -⟩ | ⟨h1, h2, -⟩ | ⟨p, u, x, y, h1, h2, rfl⟩ | ⟨p, u, x, y, h1, h2, rfl⟩ |
      ⟨p, ts, ts', h1, h2, hl, rfl⟩ | ⟨p, ts, ts', h1, h2, hl, rfl⟩
  · cases htr <;> simp_all
  · cases htr with
    | done _ => exact ⟨_, .done h2, Or.inr ⟨rfl, rfl⟩⟩
    | send h3 => rw [h1] at h3; cases h3
    | recv h3 => rw [h1] at h3; cases h3
    | selectHead h3 => rw [h1] at h3; cases h3
    | branchHead h3 => rw [h1] at h3; cases h3
    | select h3 _ => rw [h1] at h3; cases h3
    | branch h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | send h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecLocalType.Node.send.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨_, .send h2, Or.inl (List.mem_singleton.2 rfl)⟩
    | recv h3 => rw [h1] at h3; cases h3
    | selectHead h3 => rw [h1] at h3; cases h3
    | branchHead h3 => rw [h1] at h3; cases h3
    | select h3 _ => rw [h1] at h3; cases h3
    | branch h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | send h3 => rw [h1] at h3; cases h3
    | recv h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecLocalType.Node.recv.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨_, .recv h2, Or.inl (List.mem_singleton.2 rfl)⟩
    | selectHead h3 => rw [h1] at h3; cases h3
    | branchHead h3 => rw [h1] at h3; cases h3
    | select h3 _ => rw [h1] at h3; cases h3
    | branch h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | send h3 => rw [h1] at h3; cases h3
    | recv h3 => rw [h1] at h3; cases h3
    | selectHead h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecLocalType.Node.select.injEq] at h3
      obtain ⟨rfl, -⟩ := h3
      exact ⟨_, .selectHead h2, Or.inr ⟨rfl, rfl⟩⟩
    | branchHead h3 => rw [h1] at h3; cases h3
    | select h3 h4 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecLocalType.Node.select.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
        (((sameLabels_iff _ ts').1 hl).1 _ (labelLookup_mem _ _ _ h4))
      exact ⟨b, .select h2 hb, Or.inl (labelPairs_mem h4 hb)⟩
    | branch h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | send h3 => rw [h1] at h3; cases h3
    | recv h3 => rw [h1] at h3; cases h3
    | selectHead h3 => rw [h1] at h3; cases h3
    | branchHead h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecLocalType.Node.branch.injEq] at h3
      obtain ⟨rfl, -⟩ := h3
      exact ⟨_, .branchHead h2, Or.inr ⟨rfl, rfl⟩⟩
    | select h3 _ => rw [h1] at h3; cases h3
    | branch h3 h4 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecLocalType.Node.branch.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
        (((sameLabels_iff _ ts').1 hl).1 _ (labelLookup_mem _ _ _ h4))
      exact ⟨b, .branch h2 hb, Or.inl (labelPairs_mem h4 hb)⟩

/-- A successful local head check answers every observation of the second node. -/
private theorem RecLocalType.Graph.pairCheck_backward {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {graph graph' : RecLocalType.Graph P S L}
    {position : Fin graph.size} {position' : Fin graph'.size}
    {next : List (Fin graph.size × Fin graph'.size)}
    (h : graph.pairCheck graph' position position' = some next) :
    ∀ obs b, graph'.Edge position' obs b → ∃ a, graph.Edge position obs a ∧
      ((a, b) ∈ next ∨ (a = position ∧ b = position')) := by
  intro obs b htr
  rcases RecLocalType.Graph.pairCheck_eq_some h with
    ⟨-, h1, -⟩ | ⟨h2, h1, -⟩ | ⟨p, u, x, y, h2, h1, rfl⟩ | ⟨p, u, x, y, h2, h1, rfl⟩ |
      ⟨p, ts, ts', h2, h1, hl, rfl⟩ | ⟨p, ts, ts', h2, h1, hl, rfl⟩
  · cases htr <;> simp_all
  · cases htr with
    | done _ => exact ⟨_, .done h2, Or.inr ⟨rfl, rfl⟩⟩
    | send h3 => rw [h1] at h3; cases h3
    | recv h3 => rw [h1] at h3; cases h3
    | selectHead h3 => rw [h1] at h3; cases h3
    | branchHead h3 => rw [h1] at h3; cases h3
    | select h3 _ => rw [h1] at h3; cases h3
    | branch h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | send h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecLocalType.Node.send.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨_, .send h2, Or.inl (List.mem_singleton.2 rfl)⟩
    | recv h3 => rw [h1] at h3; cases h3
    | selectHead h3 => rw [h1] at h3; cases h3
    | branchHead h3 => rw [h1] at h3; cases h3
    | select h3 _ => rw [h1] at h3; cases h3
    | branch h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | send h3 => rw [h1] at h3; cases h3
    | recv h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecLocalType.Node.recv.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨_, .recv h2, Or.inl (List.mem_singleton.2 rfl)⟩
    | selectHead h3 => rw [h1] at h3; cases h3
    | branchHead h3 => rw [h1] at h3; cases h3
    | select h3 _ => rw [h1] at h3; cases h3
    | branch h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | send h3 => rw [h1] at h3; cases h3
    | recv h3 => rw [h1] at h3; cases h3
    | selectHead h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecLocalType.Node.select.injEq] at h3
      obtain ⟨rfl, -⟩ := h3
      exact ⟨_, .selectHead h2, Or.inr ⟨rfl, rfl⟩⟩
    | branchHead h3 => rw [h1] at h3; cases h3
    | select h3 h4 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecLocalType.Node.select.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
        (((sameLabels_iff ts _).1 hl).2 _ (labelLookup_mem _ _ _ h4))
      exact ⟨a, .select h2 ha, Or.inl (labelPairs_mem ha h4)⟩
    | branch h3 _ => rw [h1] at h3; cases h3
  · cases htr with
    | done h3 => rw [h1] at h3; cases h3
    | send h3 => rw [h1] at h3; cases h3
    | recv h3 => rw [h1] at h3; cases h3
    | selectHead h3 => rw [h1] at h3; cases h3
    | branchHead h3 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecLocalType.Node.branch.injEq] at h3
      obtain ⟨rfl, -⟩ := h3
      exact ⟨_, .branchHead h2, Or.inr ⟨rfl, rfl⟩⟩
    | select h3 _ => rw [h1] at h3; cases h3
    | branch h3 h4 =>
      rw [h1] at h3
      simp only [Option.some.injEq, RecLocalType.Node.branch.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
        (((sameLabels_iff ts _).1 hl).2 _ (labelLookup_mem _ _ _ h4))
      exact ⟨a, .branch h2 ha, Or.inl (labelPairs_mem ha h4)⟩

/-- Inversion of a completion edge of a local binding graph. -/
private theorem RecLocalType.Graph.edge_done_inv {P S L : Type} [DecidableEq L]
    {graph : RecLocalType.Graph P S L} {position next : Fin graph.size}
    (h : graph.Edge position .done next) : graph.head position = some .end ∧ next = position := by
  cases h with
  | done h => exact ⟨h, rfl⟩

/-- Inversion of a send edge of a local binding graph. -/
private theorem RecLocalType.Graph.edge_send_inv {P S L : Type} [DecidableEq L]
    {graph : RecLocalType.Graph P S L} {position next : Fin graph.size} {peer : P}
    {payload : S} (h : graph.Edge position (.send peer payload) next) :
    graph.head position = some (.send peer payload next) := by
  cases h with
  | send h => exact h

/-- Inversion of a receive edge of a local binding graph. -/
private theorem RecLocalType.Graph.edge_recv_inv {P S L : Type} [DecidableEq L]
    {graph : RecLocalType.Graph P S L} {position next : Fin graph.size} {peer : P}
    {payload : S} (h : graph.Edge position (.recv peer payload) next) :
    graph.head position = some (.recv peer payload next) := by
  cases h with
  | recv h => exact h

/-- Inversion of a select-head edge of a local binding graph. -/
private theorem RecLocalType.Graph.edge_selectHead_inv {P S L : Type} [DecidableEq L]
    {graph : RecLocalType.Graph P S L} {position next : Fin graph.size} {peer : P}
    (h : graph.Edge position (.selectHead peer) next) :
    ∃ targets, graph.head position = some (.select peer targets) ∧ next = position := by
  cases h with
  | selectHead h => exact ⟨_, h, rfl⟩

/-- Inversion of a branch-head edge of a local binding graph. -/
private theorem RecLocalType.Graph.edge_branchHead_inv {P S L : Type} [DecidableEq L]
    {graph : RecLocalType.Graph P S L} {position next : Fin graph.size} {peer : P}
    (h : graph.Edge position (.branchHead peer) next) :
    ∃ targets, graph.head position = some (.branch peer targets) ∧ next = position := by
  cases h with
  | branchHead h => exact ⟨_, h, rfl⟩

/-- Inversion of a labelled select edge of a local binding graph. -/
private theorem RecLocalType.Graph.edge_select_inv {P S L : Type} [DecidableEq L]
    {graph : RecLocalType.Graph P S L} {position next : Fin graph.size} {peer : P}
    {label : L} (h : graph.Edge position (.select peer label) next) :
    ∃ targets, graph.head position = some (.select peer targets) ∧
      labelLookup label targets = some next := by
  cases h with
  | select h1 h2 => exact ⟨_, h1, h2⟩

/-- Inversion of a labelled branch edge of a local binding graph. -/
private theorem RecLocalType.Graph.edge_branch_inv {P S L : Type} [DecidableEq L]
    {graph : RecLocalType.Graph P S L} {position next : Fin graph.size} {peer : P}
    {label : L} (h : graph.Edge position (.branch peer label) next) :
    ∃ targets, graph.head position = some (.branch peer targets) ∧
      labelLookup label targets = some next := by
  cases h with
  | branch h1 h2 => exact ⟨_, h1, h2⟩

/-- Bisimilar nodes of two local binding graphs pass the head check, with bisimilar successor
pairs. -/
private theorem RecLocalType.Graph.pairCheck_of_bisimilar {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {graph graph' : RecLocalType.Graph P S L}
    {position : Fin graph.size} {position' : Fin graph'.size}
    (h : _root_.Cslib.LTS.Bisimilarity graph.obsLTS graph'.obsLTS position position') :
    ∃ next, graph.pairCheck graph' position position' = some next ∧
      ∀ pair ∈ next, _root_.Cslib.LTS.Bisimilarity graph.obsLTS graph'.obsLTS pair.1 pair.2 := by
  unfold RecLocalType.Graph.pairCheck
  cases h1 : graph.head position with
  | none =>
    cases h2 : graph'.head position' with
    | none => exact ⟨[], rfl, by simp⟩
    | some node' =>
      exfalso
      cases node' with
      | «end» =>
        obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
          (RecLocalType.Graph.Edge.done (graph := graph') h2)
        cases htr
        simp_all
      | send p u x =>
        obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
          (RecLocalType.Graph.Edge.send (graph := graph') h2)
        cases htr
        simp_all
      | recv p u x =>
        obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
          (RecLocalType.Graph.Edge.recv (graph := graph') h2)
        cases htr
        simp_all
      | select p ts =>
        obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
          (RecLocalType.Graph.Edge.selectHead (graph := graph') h2)
        cases htr
        simp_all
      | branch p ts =>
        obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
          (RecLocalType.Graph.Edge.branchHead (graph := graph') h2)
        cases htr
        simp_all
      | «alias» x => exact RecLocalType.Graph.follow_ne_alias graph' _ _ x h2
  | some node =>
    cases node with
    | «end» =>
      obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecLocalType.Graph.Edge.done (graph := graph) h1)
      obtain ⟨h2, -⟩ := RecLocalType.Graph.edge_done_inv htr
      rw [h2]
      exact ⟨[], rfl, by simp⟩
    | send p u x =>
      obtain ⟨y, htr, hxy⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecLocalType.Graph.Edge.send (graph := graph) h1)
      rw [RecLocalType.Graph.edge_send_inv htr]
      exact ⟨[(x, y)], by simp, by simpa using hxy⟩
    | recv p u x =>
      obtain ⟨y, htr, hxy⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecLocalType.Graph.Edge.recv (graph := graph) h1)
      rw [RecLocalType.Graph.edge_recv_inv htr]
      exact ⟨[(x, y)], by simp, by simpa using hxy⟩
    | select p ts =>
      obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecLocalType.Graph.Edge.selectHead (graph := graph) h1)
      obtain ⟨ts', h2, -⟩ := RecLocalType.Graph.edge_selectHead_inv htr
      rw [h2]
      have hsame : sameLabels ts ts' = true := by
        refine (sameLabels_iff ts ts').2 ⟨fun entry he => ?_, fun entry he => ?_⟩
        · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (labelLookup_isSome_of_mem ts entry he)
          obtain ⟨_, htr', _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
            (RecLocalType.Graph.Edge.select (graph := graph) h1 ha)
          obtain ⟨ts'', h3, h4⟩ := RecLocalType.Graph.edge_select_inv htr'
          rw [h2] at h3
          simp only [Option.some.injEq, RecLocalType.Node.select.injEq, true_and] at h3
          subst h3
          rw [h4]
          rfl
        · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (labelLookup_isSome_of_mem ts' entry he)
          obtain ⟨_, htr', _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
            (RecLocalType.Graph.Edge.select (graph := graph') h2 hb)
          obtain ⟨ts'', h3, h4⟩ := RecLocalType.Graph.edge_select_inv htr'
          rw [h1] at h3
          simp only [Option.some.injEq, RecLocalType.Node.select.injEq, true_and] at h3
          subst h3
          rw [h4]
          rfl
      refine ⟨labelPairs ts ts', by simp [hsame], fun pair hp => ?_⟩
      obtain ⟨label, ha, hb⟩ := mem_labelPairs hp
      obtain ⟨y, htr', hxy⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecLocalType.Graph.Edge.select (graph := graph) h1 ha)
      obtain ⟨ts'', h3, h4⟩ := RecLocalType.Graph.edge_select_inv htr'
      rw [h2] at h3
      simp only [Option.some.injEq, RecLocalType.Node.select.injEq, true_and] at h3
      subst h3
      rw [hb] at h4
      cases h4
      exact hxy
    | branch p ts =>
      obtain ⟨_, htr, _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecLocalType.Graph.Edge.branchHead (graph := graph) h1)
      obtain ⟨ts', h2, -⟩ := RecLocalType.Graph.edge_branchHead_inv htr
      rw [h2]
      have hsame : sameLabels ts ts' = true := by
        refine (sameLabels_iff ts ts').2 ⟨fun entry he => ?_, fun entry he => ?_⟩
        · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (labelLookup_isSome_of_mem ts entry he)
          obtain ⟨_, htr', _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
            (RecLocalType.Graph.Edge.branch (graph := graph) h1 ha)
          obtain ⟨ts'', h3, h4⟩ := RecLocalType.Graph.edge_branch_inv htr'
          rw [h2] at h3
          simp only [Option.some.injEq, RecLocalType.Node.branch.injEq, true_and] at h3
          subst h3
          rw [h4]
          rfl
        · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (labelLookup_isSome_of_mem ts' entry he)
          obtain ⟨_, htr', _⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
            (RecLocalType.Graph.Edge.branch (graph := graph') h2 hb)
          obtain ⟨ts'', h3, h4⟩ := RecLocalType.Graph.edge_branch_inv htr'
          rw [h1] at h3
          simp only [Option.some.injEq, RecLocalType.Node.branch.injEq, true_and] at h3
          subst h3
          rw [h4]
          rfl
      refine ⟨labelPairs ts ts', by simp [hsame], fun pair hp => ?_⟩
      obtain ⟨label, ha, hb⟩ := mem_labelPairs hp
      obtain ⟨y, htr', hxy⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecLocalType.Graph.Edge.branch (graph := graph) h1 ha)
      obtain ⟨ts'', h3, h4⟩ := RecLocalType.Graph.edge_branch_inv htr'
      rw [h2] at h3
      simp only [Option.some.injEq, RecLocalType.Node.branch.injEq, true_and] at h3
      subst h3
      rw [hb] at h4
      cases h4
      exact hxy
    | «alias» x => exact absurd h1 (RecLocalType.Graph.follow_ne_alias graph _ _ x)

/-- Soundness of the exploration: a `true` answer leaves a set of checked pairs closed under
successors and containing every pair that was seen or pending. -/
private theorem RecLocalType.Graph.explore_sound {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] (graph graph' : RecLocalType.Graph P S L) :
    ∀ (fuel : Nat) (work : List (Fin graph.size × Fin graph'.size)) (seen : List (Nat × Nat)),
      graph.explore graph' fuel work seen = true →
      (∀ a b, (a.val, b.val) ∈ seen → ∃ next, graph.pairCheck graph' a b = some next ∧
        ∀ pair ∈ next, (pair.1.val, pair.2.val) ∈ seen ∨ pair ∈ work) →
      ∃ seen' : List (Nat × Nat),
        (∀ a b, (a.val, b.val) ∈ seen' → ∃ next, graph.pairCheck graph' a b = some next ∧
          ∀ pair ∈ next, (pair.1.val, pair.2.val) ∈ seen') ∧
        ∀ pair : Fin graph.size × Fin graph'.size,
          ((pair.1.val, pair.2.val) ∈ seen ∨ pair ∈ work) → (pair.1.val, pair.2.val) ∈ seen'
  | 0, _, _, h, _ => by simp [RecLocalType.Graph.explore] at h
  | _ + 1, [], seen, _, hinv => ⟨seen, fun a b hab => by
      obtain ⟨next, h1, h2⟩ := hinv a b hab
      exact ⟨next, h1, fun pair hp => (h2 pair hp).resolve_right (by simp)⟩,
      fun pair hp => hp.resolve_right (by simp)⟩
  | fuel + 1, (a, b) :: rest, seen, h, hinv => by
    simp only [RecLocalType.Graph.explore] at h
    split at h
    · rename_i hcon
      have hmem : (a.val, b.val) ∈ seen := List.contains_iff_mem.1 hcon
      obtain ⟨seen', h1, h2⟩ := RecLocalType.Graph.explore_sound graph graph' fuel rest seen h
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
        obtain ⟨seen', h1, h2⟩ := RecLocalType.Graph.explore_sound graph graph' fuel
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
private theorem RecLocalType.Graph.card_unseen {P S L : Type}
    (graph graph' : RecLocalType.Graph P S L) (seen : List (Nat × Nat))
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
private theorem RecLocalType.Graph.explore_complete {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] (graph graph' : RecLocalType.Graph P S L) (bound : Nat)
    (hbound : ∀ a b next, graph.pairCheck graph' a b = some next → next.length ≤ bound) :
    ∀ (fuel : Nat) (work : List (Fin graph.size × Fin graph'.size)) (seen : List (Nat × Nat)),
      (∀ pair ∈ work, _root_.Cslib.LTS.Bisimilarity graph.obsLTS graph'.obsLTS pair.1 pair.2) →
      work.length + bound * (Finset.univ.filter (fun pair : Fin graph.size × Fin graph'.size =>
        (pair.1.val, pair.2.val) ∉ seen)).card < fuel →
      graph.explore graph' fuel work seen = true
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _, _, _ => rfl
  | fuel + 1, (a, b) :: rest, seen, hwork, hfuel => by
    simp only [RecLocalType.Graph.explore]
    split
    · apply RecLocalType.Graph.explore_complete graph graph' bound hbound fuel rest seen
        (fun pair hp => hwork pair (List.mem_cons_of_mem _ hp))
      simp only [List.length_cons] at hfuel
      omega
    · rename_i hcon
      have hnot : (a.val, b.val) ∉ seen := fun hm => hcon (List.contains_iff_mem.2 hm)
      obtain ⟨next, hnext, hbis⟩ :=
        RecLocalType.Graph.pairCheck_of_bisimilar (hwork (a, b) List.mem_cons_self)
      rw [hnext]
      have hlen := hbound a b next hnext
      have hcard := RecLocalType.Graph.card_unseen graph graph' seen a b hnot
      apply RecLocalType.Graph.explore_complete graph graph' bound hbound fuel (next ++ rest)
        ((a.val, b.val) :: seen) (fun pair hp => by
          rcases List.mem_append.1 hp with hp | hp
          · exact hbis pair hp
          · exact hwork pair (List.mem_cons_of_mem _ hp))
      simp only [List.length_cons] at hfuel
      rw [List.length_append]
      rw [← hcard, Nat.mul_add, Nat.mul_one] at hfuel
      omega

/-- Select nodes of the binding graph of a closed guarded local type have fewer
successors than the graph has nodes. -/
private theorem RecLocalType.length_select_resolve {P S L : Type} {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) (position : Fin T.resolve.size) {peer : P}
    {targets : List (L × Fin T.resolve.size)}
    (h : T.resolve.head position = some (.select peer targets)) :
    targets.length < T.resolve.size := by
  obtain ⟨target, node, c, c', hraw, -, hhead, -, -, -, hok⟩ :=
    RecLocalType.head_resolve hc hg position
  rw [hhead] at h
  obtain ⟨d, -, -, -, hmatch⟩ := hok
  rw [hraw] at hmatch
  cases node with
  | select p ts =>
    simp only [RecLocalType.Node.map, Option.some.injEq, RecLocalType.Node.select.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨_, -, -, hlen⟩ := hmatch
    rw [List.length_map]
    rw [RecLocalType.length_rawNodes] at hlen
    exact hlen
  | «end» => simp [RecLocalType.Node.map] at h
  | send p u x => simp [RecLocalType.Node.map] at h
  | recv p u x => simp [RecLocalType.Node.map] at h
  | branch p ts => simp [RecLocalType.Node.map] at h
  | «alias» x => simp [RecLocalType.Node.map] at h

/-- Branch nodes of the binding graph of a closed guarded local type have fewer
successors than the graph has nodes. -/
private theorem RecLocalType.length_branch_resolve {P S L : Type} {T : RecLocalType P S L}
    (hc : T.Closed) (hg : T.Guarded) (position : Fin T.resolve.size) {peer : P}
    {targets : List (L × Fin T.resolve.size)}
    (h : T.resolve.head position = some (.branch peer targets)) :
    targets.length < T.resolve.size := by
  obtain ⟨target, node, c, c', hraw, -, hhead, -, -, -, hok⟩ :=
    RecLocalType.head_resolve hc hg position
  rw [hhead] at h
  obtain ⟨d, -, -, -, hmatch⟩ := hok
  rw [hraw] at hmatch
  cases node with
  | branch p ts =>
    simp only [RecLocalType.Node.map, Option.some.injEq, RecLocalType.Node.branch.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨_, -, -, hlen⟩ := hmatch
    rw [List.length_map]
    rw [RecLocalType.length_rawNodes] at hlen
    exact hlen
  | «end» => simp [RecLocalType.Node.map] at h
  | send p u x => simp [RecLocalType.Node.map] at h
  | recv p u x => simp [RecLocalType.Node.map] at h
  | select p ts => simp [RecLocalType.Node.map] at h
  | «alias» x => simp [RecLocalType.Node.map] at h

/-- Every successful head check on two local binding graphs of closed guarded types yields at
most as many successor pairs as the two graphs have nodes together. -/
private theorem RecLocalType.length_pairCheck_resolve {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {T T' : RecLocalType P S L} (hc : T.Closed)
    (hg : T.Guarded) :
    ∀ a b next, T.resolve.pairCheck T'.resolve a b = some next →
      next.length ≤ T.resolve.size + T'.resolve.size := by
  intro a b next h
  have hn : T.resolve.size = T.nodeCount := rfl
  have h1 := T.nodeCount_pos
  rcases RecLocalType.Graph.pairCheck_eq_some h with
    ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl⟩ |
      ⟨_, ts, ts', hts, -, -, rfl⟩ | ⟨_, ts, ts', hts, -, -, rfl⟩
  · simp
  · simp
  · simp only [List.length_singleton]
    omega
  · simp only [List.length_singleton]
    omega
  · have := RecLocalType.length_select_resolve hc hg a hts
    have := length_labelPairs_le ts ts'
    omega
  · have := RecLocalType.length_branch_resolve hc hg a hts
    have := length_labelPairs_le ts ts'
    omega

/-- `treeEqB` decides the observation relation `TreeEq` on closed guarded recursive local
types; it does not check label validity. -/
theorem RecLocalType.treeEqB_iff {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {T T' : RecLocalType P S L} (hc : T.Closed) (hg : T.Guarded)
    (hc' : T'.Closed) (hg' : T'.Guarded) : T.treeEqB T' = true ↔ T.TreeEq T' := by
  have hG := RecLocalType.resolve_adequate hc hg
  have hG' := RecLocalType.resolve_adequate hc' hg'
  simp only [RecLocalType.treeEqB]
  constructor
  · intro h
    obtain ⟨seen, hclosed, hroot⟩ := RecLocalType.Graph.explore_sound _ _ _ _ _ h
      (fun a b hab => by simp at hab)
    have hbis : _root_.Cslib.LTS.Bisimilarity T.resolve.obsLTS T'.resolve.obsLTS
        T.resolve.root T'.resolve.root := by
      refine ⟨fun a b => (a.val, b.val) ∈ seen, hroot _ (Or.inr (List.mem_singleton.2 rfl)), ?_⟩
      intro a b hab obs
      obtain ⟨next, hnext, hsucc⟩ := hclosed a b hab
      refine ⟨fun a' htr => ?_, fun b' htr => ?_⟩
      · obtain ⟨b', h1, h2⟩ := RecLocalType.Graph.pairCheck_forward hnext obs a' htr
        refine ⟨b', h1, ?_⟩
        rcases h2 with h2 | ⟨rfl, rfl⟩
        · exact hsucc _ h2
        · exact hab
      · obtain ⟨a', h1, h2⟩ := RecLocalType.Graph.pairCheck_backward hnext obs b' htr
        refine ⟨a', h1, ?_⟩
        rcases h2 with h2 | ⟨rfl, rfl⟩
        · exact hsucc _ h2
        · exact hab
    exact _root_.Cslib.LTS.Bisimilarity.trans hG
      (_root_.Cslib.LTS.Bisimilarity.trans hbis (_root_.Cslib.LTS.Bisimilarity.symm hG'))
  · intro h
    have hbis := _root_.Cslib.LTS.Bisimilarity.trans (_root_.Cslib.LTS.Bisimilarity.symm hG)
      (_root_.Cslib.LTS.Bisimilarity.trans h hG')
    apply RecLocalType.Graph.explore_complete _ _ _ (RecLocalType.length_pairCheck_resolve hc hg)
    · intro pair hp
      rw [List.mem_singleton] at hp
      subst hp
      exact hbis
    · have hU := Finset.card_filter_le
        (Finset.univ : Finset (Fin T.resolve.size × Fin T'.resolve.size))
        (fun pair => (pair.1.val, pair.2.val) ∉ ([] : List (Nat × Nat)))
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hU
      have h1 : 0 < T.resolve.size * T'.resolve.size :=
        Nat.mul_pos T.nodeCount_pos T'.nodeCount_pos
      have h2 := Nat.mul_le_mul_left (T.resolve.size + T'.resolve.size) hU
      have h3 : T.resolve.size * T'.resolve.size * (T.resolve.size + T'.resolve.size + 1) =
          (T.resolve.size + T'.resolve.size) * (T.resolve.size * T'.resolve.size) +
            T.resolve.size * T'.resolve.size := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (T.resolve.size * T'.resolve.size)]
      rw [List.length_singleton, h3]
      omega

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
private theorem GlobalType.Branches.labels_toRec {P S L : Type} :
    ∀ (branches : GlobalType.Branches P S L), branches.toRec.labels = branches.labels
  | .nil => rfl
  | .cons label _ tail => by
    change (RecGlobalType.Branches.cons label _ tail.toRec).labels = _
    rw [RecGlobalType.Branches.labels_cons, GlobalType.Branches.labels_toRec tail]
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
      | msg h => exact .msg (ih.1 h)
    · intro h
      cases h with
      | msg h => exact .msg (ih.2 h)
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
private theorem LocalType.Branches.labels_toRec {P S L : Type} :
    ∀ (branches : LocalType.Branches P S L), branches.toRec.labels = branches.labels
  | .nil => rfl
  | .cons label _ tail => by
    change (RecLocalType.Branches.cons label _ tail.toRec).labels = _
    rw [RecLocalType.Branches.labels_cons, LocalType.Branches.labels_toRec tail,
      LocalType.Branches.labels_cons]
end

/-- The embedding commutes with `lookup`. -/
private theorem LocalType.Branches.lookup_toRec {P S L : Type} [DecidableEq L] :
    ∀ (branches : LocalType.Branches P S L) (label : L),
      branches.toRec.lookup label = (branches.lookup label).map LocalType.toRec
  | .nil, _ => rfl
  | .cons entryLabel _ tail, label => by
    change (RecLocalType.Branches.cons entryLabel _ tail.toRec).lookup label = _
    by_cases hl : label = entryLabel
    · simp [RecLocalType.Branches.lookup, LocalType.Branches.lookup, hl]
    · simp only [RecLocalType.Branches.lookup, LocalType.Branches.lookup, hl, ↓reduceIte]
      exact LocalType.Branches.lookup_toRec tail label

/-- An embedded finite local type is its own head normal form. -/
private theorem LocalType.hnf_toRec {P S L : Type} (T : LocalType P S L) :
    T.toRec.hnf = T.toRec := by
  apply RecLocalType.hnf_of_leadingMus_eq_zero
  cases T <;> rfl

mutual
/-- Regular-tree equality of embedded finite local types is brace equality, by structural
recursion on the first type. -/
private theorem LocalType.treeEq_toRec_iff_aux {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] :
    ∀ (T T' : LocalType P S L), T.WellFormed → T'.WellFormed →
      (T.toRec.TreeEq T'.toRec ↔ T.braceEq T' = true)
  | .end, T', _, _ => by
    rw [RecLocalType.treeEq_iff_head (LocalType.toRec_closed _) (LocalType.toRec_guarded _)
      (LocalType.toRec_closed T') (LocalType.toRec_guarded T'), LocalType.hnf_toRec,
      LocalType.hnf_toRec]
    cases T' with
    | «end» => exact ⟨fun _ => rfl, fun _ => .done⟩
    | _ => exact ⟨fun h => (by cases h), fun h => (by simp [LocalType.braceEq] at h)⟩
  | .send peer payload next, T', hT, hT' => by
    rw [RecLocalType.treeEq_iff_head (LocalType.toRec_closed _) (LocalType.toRec_guarded _)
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
        | send h => exact ⟨⟨rfl, rfl⟩, ih.1 h⟩
      · rintro ⟨⟨rfl, rfl⟩, h⟩
        exact .send (ih.2 h)
    | _ => exact ⟨fun h => (by cases h), fun h => (by simp [LocalType.braceEq] at h)⟩
  | .recv peer payload next, T', hT, hT' => by
    rw [RecLocalType.treeEq_iff_head (LocalType.toRec_closed _) (LocalType.toRec_guarded _)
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
        | recv h => exact ⟨⟨rfl, rfl⟩, ih.1 h⟩
      · rintro ⟨⟨rfl, rfl⟩, h⟩
        exact .recv (ih.2 h)
    | _ => exact ⟨fun h => (by cases h), fun h => (by simp [LocalType.braceEq] at h)⟩
  | .select peer branches, T', hT, hT' => by
    rw [RecLocalType.treeEq_iff_head (LocalType.toRec_closed _) (LocalType.toRec_guarded _)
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
        | select hlab hcont =>
          refine ⟨rfl, fun label => ?_, fun label x x' hx hx' => ?_⟩
          · rw [← LocalType.Branches.labels_toRec, ← LocalType.Branches.labels_toRec]
            exact hlab label
          · exact (ihB label x hx x' (LocalType.Branches.wellFormed_of_lookup _ _ _ hbs' hx')).1
              (hcont label _ _ (by rw [LocalType.Branches.lookup_toRec, hx]; rfl)
                (by rw [LocalType.Branches.lookup_toRec, hx']; rfl))
      · rintro ⟨rfl, hlab, hcont⟩
        refine .select (fun label => ?_) (fun label y y' hy hy' => ?_)
        · rw [LocalType.Branches.labels_toRec, LocalType.Branches.labels_toRec]
          exact hlab label
        · rw [LocalType.Branches.lookup_toRec] at hy hy'
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
          obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 hy'
          exact (ihB label x hx x' (LocalType.Branches.wellFormed_of_lookup _ _ _ hbs' hx')).2
            (hcont label x x' hx hx')
    | _ => exact ⟨fun h => (by cases h), fun h => (by simp [LocalType.braceEq] at h)⟩
  | .branch peer branches, T', hT, hT' => by
    rw [RecLocalType.treeEq_iff_head (LocalType.toRec_closed _) (LocalType.toRec_guarded _)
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
        | branch hlab hcont =>
          refine ⟨rfl, fun label => ?_, fun label x x' hx hx' => ?_⟩
          · rw [← LocalType.Branches.labels_toRec, ← LocalType.Branches.labels_toRec]
            exact hlab label
          · exact (ihB label x hx x' (LocalType.Branches.wellFormed_of_lookup _ _ _ hbs' hx')).1
              (hcont label _ _ (by rw [LocalType.Branches.lookup_toRec, hx]; rfl)
                (by rw [LocalType.Branches.lookup_toRec, hx']; rfl))
      · rintro ⟨rfl, hlab, hcont⟩
        refine .branch (fun label => ?_) (fun label y y' hy hy' => ?_)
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
