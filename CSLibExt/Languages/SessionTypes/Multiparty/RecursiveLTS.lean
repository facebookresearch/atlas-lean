/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.SessionTypes.Multiparty.LTS
public import CSLibExt.Languages.SessionTypes.Multiparty.RecursiveProjection

/-!
# Multiparty session types: synchronous LTS of guarded recursive global types

Synchronous, participant-addressed transition systems of closed, action-guarded,
equi-recursive global and local types, extending `Multiparty.LTS` with recursion. This is a
source-qualified specialization of Honda, Yoshida and Carbone, *Multiparty Asynchronous
Session Types*, JACM 63(1), 2016: guarded equi-recursion and plain merging (9:13, 9:22), and
global and local types read as regular trees (Appendix A, 9:46-47). The source's
asynchronous transitions, queues and channel indices (9:29-38) are not modelled.

The rules are those of `Multiparty.LTS`, with the same labels and actions:
* a message or a chosen branch steps at the head;
* an interaction under a message or choice prefix steps only when neither prefix participant
  occurs in the moving label (all four disjointness premises, not the source's asynchronous
  side condition), and under a choice only when the branch list is nonempty and every branch
  steps by that same label, keeping labels and their order;
* a recursion binder steps as its one-step unfolding. Folding and unfolding have no label of
  their own, and step derivations are finite (the relations are inductive).

Projection soundness and preservation of well-formedness are stated for the projectability
of `Multiparty.RecursiveProjection`: a conservative selection, not the source's printed
clause for recursion, which rejects some protocols on purpose, for example
`μt.p→s{again:t, exit:r→s:U.end}` for `r`. Soundness holds up to regular-tree equality.

Contents:
* the global steps `RecGlobalType.Step` and `RecGlobalType.Branches.Step`, the local steps
  `RecLocalType.Step`, and both transition systems as `Cslib.LTS`;
* transport of steps along regular-tree equality, and uniqueness of local steps up to it;
* preservation of well-formedness, and projection soundness for the sender, the receiver and
  every other role;
* agreement with the steps of finite global types under `GlobalType.toRec`.

Project-specific, not from the source: the de Bruijn presentation and the theorem statements.
No progress, fairness, completeness or maximal-projectability claim is made, and the source's
coherence theorem (9:23) is not claimed verbatim.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SessionTypes

/-! ## Global steps -/

mutual
/-- Synchronous steps of recursive global types. A message or a chosen branch steps at the
head. Under a message or choice prefix, an interaction steps when neither prefix participant
occurs in the moving label; choice congruence also needs a nonempty branch list. A recursion
binder steps as its one-step unfolding, with no label of its own. -/
inductive RecGlobalType.Step {P S L : Type} :
    RecGlobalType P S L → GlobalType.Label P S L → RecGlobalType P S L → Prop where
  | msg {sender receiver : P} {payload : S} {next : RecGlobalType P S L} :
    RecGlobalType.Step (.msg sender receiver payload next) (.msg sender receiver payload) next
  | choice {sender receiver : P} {branches : RecGlobalType.Branches P S L} {label : L}
    {next : RecGlobalType P S L} :
    (label, next) ∈ branches.entries →
      RecGlobalType.Step (.choice sender receiver branches) (.choice sender receiver label)
        next
  | msgCongr {sender receiver : P} {payload : S} {next next' : RecGlobalType P S L}
    {label : GlobalType.Label P S L} :
    RecGlobalType.Step next label next' →
      sender ≠ label.sender → sender ≠ label.receiver →
      receiver ≠ label.sender → receiver ≠ label.receiver →
      RecGlobalType.Step (.msg sender receiver payload next) label
        (.msg sender receiver payload next')
  | choiceCongr {sender receiver : P} {branches branches' : RecGlobalType.Branches P S L}
    {label : GlobalType.Label P S L} :
    RecGlobalType.Branches.Step branches label branches' → branches ≠ .nil →
      sender ≠ label.sender → sender ≠ label.receiver →
      receiver ≠ label.sender → receiver ≠ label.receiver →
      RecGlobalType.Step (.choice sender receiver branches) label
        (.choice sender receiver branches')
  | mu {body next : RecGlobalType P S L} {label : GlobalType.Label P S L} :
    RecGlobalType.Step (RecGlobalType.mu body).unfold label next →
      RecGlobalType.Step (.mu body) label next

/-- Every branch of a branch list steps by the same global label; labels and their order are
kept. -/
inductive RecGlobalType.Branches.Step {P S L : Type} :
    RecGlobalType.Branches P S L → GlobalType.Label P S L →
      RecGlobalType.Branches P S L → Prop where
  | nil {label : GlobalType.Label P S L} : RecGlobalType.Branches.Step .nil label .nil
  | cons {label : L} {head head' : RecGlobalType P S L}
    {tail tail' : RecGlobalType.Branches P S L} {stepLabel : GlobalType.Label P S L} :
    RecGlobalType.Step head stepLabel head' →
      RecGlobalType.Branches.Step tail stepLabel tail' →
      RecGlobalType.Branches.Step (.cons label head tail) stepLabel (.cons label head' tail')
end

/-! ## Local steps -/

/-- Steps of one recursive local end point: a send, a receive, the selection of a branch or
the offer of a branch at the head. A recursion binder steps as its one-step unfolding, with
no action of its own. -/
inductive RecLocalType.Step {P S L : Type} :
    RecLocalType P S L → LocalType.Action P S L → RecLocalType P S L → Prop where
  | send {peer : P} {payload : S} {next : RecLocalType P S L} :
    RecLocalType.Step (.send peer payload next) (.send peer payload) next
  | recv {peer : P} {payload : S} {next : RecLocalType P S L} :
    RecLocalType.Step (.recv peer payload next) (.recv peer payload) next
  | select {peer : P} {branches : RecLocalType.Branches P S L} {label : L}
    {next : RecLocalType P S L} :
    (label, next) ∈ branches.entries →
      RecLocalType.Step (.select peer branches) (.select peer label) next
  | branch {peer : P} {branches : RecLocalType.Branches P S L} {label : L}
    {next : RecLocalType P S L} :
    (label, next) ∈ branches.entries →
      RecLocalType.Step (.branch peer branches) (.branch peer label) next
  | mu {body next : RecLocalType P S L} {action : LocalType.Action P S L} :
    RecLocalType.Step (RecLocalType.mu body).unfold action next →
      RecLocalType.Step (.mu body) action next

/-- The synchronous LTS of recursive global types as a `Cslib.LTS`. -/
def RecGlobalType.lts {P S L : Type} :
    _root_.Cslib.LTS (RecGlobalType P S L) (GlobalType.Label P S L) :=
  ⟨RecGlobalType.Step⟩

/-- The LTS of recursive local types as a `Cslib.LTS`. -/
def RecLocalType.lts {P S L : Type} :
    _root_.Cslib.LTS (RecLocalType P S L) (LocalType.Action P S L) :=
  ⟨RecLocalType.Step⟩

/-! ## Transport along regular-tree equality -/

/-- Global steps are transported along regular-tree equality: a step of a closed, guarded,
label-valid type is matched by every tree-equal label-valid type, with tree-equal targets. -/
theorem RecGlobalType.Step.treeEq_transport {P S L : Type} [DecidableEq L]
    {G G' H : RecGlobalType P S L} {ℓ : GlobalType.Label P S L} (hc : G.Closed)
    (hg : G.Guarded) (hl : G.LabelsValid) (hl' : H.LabelsValid) (hGH : G.TreeEq H)
    (hs : G.Step ℓ G') : ∃ H', H.Step ℓ H' ∧ G'.TreeEq H' := by
  sorry

/-- Local steps are transported along regular-tree equality: a step of a closed, guarded,
label-valid local type is matched by every tree-equal local type, with tree-equal targets. -/
theorem RecLocalType.Step.treeEq_transport {P S L : Type} [DecidableEq L]
    {T T' U : RecLocalType P S L} {a : LocalType.Action P S L} (hc : T.Closed)
    (hg : T.Guarded) (hl : T.LabelsValid) (hTU : T.TreeEq U) (hs : T.Step a T') :
    ∃ U', U.Step a U' ∧ T'.TreeEq U' := by
  sorry

/-- Local steps of a label-valid type are unique up to regular-tree equality: two steps by
one action reach tree-equal targets. -/
theorem RecLocalType.Step.treeEq_unique {P S L : Type} [DecidableEq L]
    {T T₁ T₂ : RecLocalType P S L} {a : LocalType.Action P S L} (hl : T.LabelsValid)
    (h₁ : T.Step a T₁) (h₂ : T.Step a T₂) : T₁.TreeEq T₂ := by
  sorry

/-! ## Well-formedness and projection -/

/-- Global steps preserve well-formedness. -/
theorem RecGlobalType.WellFormed.step {P S L : Type} [DecidableEq P] [DecidableEq L]
    {G G' : RecGlobalType P S L} {ℓ : GlobalType.Label P S L} (hG : G.WellFormed)
    (hs : G.Step ℓ G') : G'.WellFormed := by
  sorry

/-- Projection soundness for global steps, up to regular-tree equality. A step of a
well-formed type has distinct sender and receiver, and every role has projections `T` before
and `T'` after the step such that: the sender's `T` steps by the sender's action, and the
receiver's `T` by the receiver's action, to a type tree-equal to `T'`; for every other role,
`T` and `T'` are tree-equal. -/
theorem RecGlobalType.project_step_sound {P S L : Type} [DecidableEq P] [DecidableEq L]
    {G G' : RecGlobalType P S L} {ℓ : GlobalType.Label P S L} (hG : G.WellFormed)
    (hs : G.Step ℓ G') :
    ℓ.sender ≠ ℓ.receiver ∧ ∀ r, ∃ T T', RecGlobalType.Projects r G T ∧
      RecGlobalType.Projects r G' T' ∧
      (r = ℓ.sender → ∃ T'', T.Step ℓ.senderAction T'' ∧ T''.TreeEq T') ∧
      (r = ℓ.receiver → ∃ T'', T.Step ℓ.receiverAction T'' ∧ T''.TreeEq T') ∧
      (r ≠ ℓ.sender → r ≠ ℓ.receiver → T.TreeEq T') := by
  sorry

/-! ## Agreement with finite steps -/

/-- F5: the embedding of finite global types preserves and reflects steps. -/
theorem GlobalType.step_toRec_iff {P S L : Type} {G G' : GlobalType P S L}
    {ℓ : GlobalType.Label P S L} : G.Step ℓ G' ↔ G.toRec.Step ℓ G'.toRec := by
  sorry

/-- F5: every step of an embedded finite global type lands in the image of the embedding. -/
theorem GlobalType.step_toRec_image {P S L : Type} {G : GlobalType P S L}
    {ℓ : GlobalType.Label P S L} {X : RecGlobalType P S L} (h : G.toRec.Step ℓ X) :
    ∃ G' : GlobalType P S L, G'.toRec = X := by
  sorry

end Cslib.SessionTypes
