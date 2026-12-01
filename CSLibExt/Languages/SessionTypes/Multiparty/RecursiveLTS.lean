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

/-- A step of an iterated unfolding is a step of the type. -/
private theorem RecGlobalType.Step.of_iterate {P S L : Type} {ℓ : GlobalType.Label P S L}
    {Y : RecGlobalType P S L} :
    ∀ (k : Nat) (X : RecGlobalType P S L), (RecGlobalType.Step (RecType.unfold^[k] X)) ℓ Y →
      X.Step ℓ Y
  | 0, _, h => h
  | k + 1, X, h => by
    rw [Function.iterate_succ_apply] at h
    have h' := RecGlobalType.Step.of_iterate k _ h
    cases X with
    | mu body => exact .mu h'
    | _ => exact h'

/-- A step of the head normal form is a step of the type. -/
private theorem RecGlobalType.Step.of_hnf {P S L : Type} {G Y : RecGlobalType P S L}
    {ℓ : GlobalType.Label P S L} (h : (RecGlobalType.Step G.hnf) ℓ Y) : G.Step ℓ Y :=
  RecGlobalType.Step.of_iterate G.leadingMus G h

/-- A step of an iterated unfolding is a step of the local type. -/
private theorem RecLocalType.Step.of_iterate {P S L : Type} {a : LocalType.Action P S L}
    {Y : RecLocalType P S L} :
    ∀ (k : Nat) (X : RecLocalType P S L), (RecLocalType.Step (RecType.unfold^[k] X)) a Y →
      X.Step a Y
  | 0, _, h => h
  | k + 1, X, h => by
    rw [Function.iterate_succ_apply] at h
    have h' := RecLocalType.Step.of_iterate k _ h
    cases X with
    | mu body => exact .mu h'
    | _ => exact h'

/-- A step of the head normal form is a step of the local type. -/
private theorem RecLocalType.Step.of_hnf {P S L : Type} {T Y : RecLocalType P S L}
    {a : LocalType.Action P S L} (h : (RecLocalType.Step T.hnf) a Y) : T.Step a Y :=
  RecLocalType.Step.of_iterate T.leadingMus T h

/-- The head normal form of a label-valid local type is label-valid. -/
private theorem RecLocalType.labelsValid_hnf' {P S L : Type} {T : RecLocalType P S L}
    (h : T.LabelsValid) : T.hnf.LabelsValid := by
  unfold RecType.hnf
  generalize T.leadingMus = n
  induction n generalizing T with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (RecLocalType.labelsValid_unfold h)

/-- The head normal form of a message is itself. -/
private theorem RecGlobalType.hnf_msg' {P S L : Type} (p q : P) (u : S)
    (n : RecGlobalType P S L) : (RecGlobalType.msg p q u n).hnf = .msg p q u n := rfl

/-- The head normal form of a choice is itself. -/
private theorem RecGlobalType.hnf_choice' {P S L : Type} (p q : P)
    (bs : RecGlobalType.Branches P S L) :
    (RecGlobalType.choice p q bs).hnf = RecGlobalType.choice p q bs :=
  rfl

/-- The head normal form of a send is itself. -/
private theorem RecLocalType.hnf_send' {P S L : Type} (q : P) (u : S) (n : RecLocalType P S L) :
    (RecLocalType.send q u n).hnf = .send q u n := rfl

/-- The head normal form of a receive is itself. -/
private theorem RecLocalType.hnf_recv' {P S L : Type} (p : P) (u : S) (n : RecLocalType P S L) :
    (RecLocalType.recv p u n).hnf = .recv p u n := rfl

/-- The head normal form of a select is itself. -/
private theorem RecLocalType.hnf_select' {P S L : Type} (q : P)
    (ts : RecLocalType.Branches P S L) : (RecLocalType.select q ts).hnf = .select q ts := rfl

/-- The head normal form of a branch is itself. -/
private theorem RecLocalType.hnf_branch' {P S L : Type} (p : P)
    (ts : RecLocalType.Branches P S L) : (RecLocalType.branch p ts).hnf = .branch p ts := rfl

/-! Labelled successor lists -/

/-- Entrywise related lists with equal labels have equal label lists. -/
private theorem map_fst_of_forall₂' {L α β : Type} {R : L × α → L × β → Prop} :
    ∀ {xs : List (L × α)} {ys : List (L × β)},
      List.Forall₂ (fun x y => x.1 = y.1 ∧ R x y) xs ys → xs.map Prod.fst = ys.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons h t => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h.1, map_fst_of_forall₂' t⟩

/-- `List.lookup` follows an entrywise relation with equal labels, forwards. -/
private theorem labelLookup_forall₂ {L α β : Type} [DecidableEq L] {R : L × α → L × β → Prop}
    (l : L) : ∀ {xs : List (L × α)} {ys : List (L × β)},
      List.Forall₂ (fun x y => x.1 = y.1 ∧ R x y) xs ys →
        ∀ a, List.lookup l xs = some a → ∃ b, List.lookup l ys = some b ∧ R (l, a) (l, b)
  | _, _, .nil, _, h => by simp [List.lookup] at h
  | (l0, a0) :: _, (l1, b1) :: _, .cons hxy t, a, h => by
    obtain ⟨h1, h2⟩ := hxy
    simp only at h1
    subst h1
    by_cases hl : l = l0
    · subst hl
      simp only [lookup_cons_ite', ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      exact ⟨b1, rfl, h2⟩
    · simp only [lookup_cons_ite', hl, ↓reduceIte] at h ⊢
      exact labelLookup_forall₂ l t a h

/-- `List.lookup` follows an entrywise relation with equal labels, backwards. -/
private theorem labelLookup_forall₂_rev {L α β : Type} [DecidableEq L]
    {R : L × α → L × β → Prop} (l : L) : ∀ {xs : List (L × α)} {ys : List (L × β)},
      List.Forall₂ (fun x y => x.1 = y.1 ∧ R x y) xs ys →
        ∀ b, List.lookup l ys = some b → ∃ a, List.lookup l xs = some a ∧ R (l, a) (l, b)
  | _, _, .nil, _, h => by simp [List.lookup] at h
  | (l0, a0) :: _, (l1, b1) :: _, .cons hxy t, b, h => by
    obtain ⟨h1, h2⟩ := hxy
    simp only at h1
    subst h1
    by_cases hl : l = l0
    · subst hl
      simp only [lookup_cons_ite', ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      exact ⟨a0, rfl, h2⟩
    · simp only [lookup_cons_ite', hl, ↓reduceIte] at h ⊢
      exact labelLookup_forall₂_rev l t b h

/-- Every element of the second list of an entrywise relation has a partner in the first. -/
private theorem exists_of_forall₂_rev {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hxy t, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨x, hx, hr⟩ := exists_of_forall₂_rev t y h
      exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

/-! Branch lists -/

/-- Global `lookup` is `List.lookup` on the entries. -/
private theorem RecGlobalType.Branches.lookup_eq' {P S L : Type} [DecidableEq L] (l : L) :
    ∀ (bs : RecGlobalType.Branches P S L), bs.lookup l = List.lookup l bs.entries
  | .nil => rfl
  | .cons label head tail => by
    by_cases hl : l = label
    · simp [RecType.Branches.lookup, RecType.Branches.entries, hl]
    · simp only [RecType.Branches.lookup, RecType.Branches.entries, lookup_cons_ite', hl,
        ↓reduceIte]
      exact RecGlobalType.Branches.lookup_eq' l tail

/-- Local `lookup` is `List.lookup` on the entries. -/
private theorem RecLocalType.Branches.lookup_eq' {P S L : Type} [DecidableEq L] (l : L) :
    ∀ (ts : RecLocalType.Branches P S L), ts.lookup l = List.lookup l ts.entries
  | .nil => rfl
  | .cons label head tail => by
    by_cases hl : l = label
    · simp [RecType.Branches.lookup, RecType.Branches.entries, hl]
    · simp only [RecType.Branches.lookup, RecType.Branches.entries, lookup_cons_ite', hl,
        ↓reduceIte]
      exact RecLocalType.Branches.lookup_eq' l tail

/-- The entries of a global branch list are closed exactly when the list is. -/
private theorem RecGlobalType.Branches.closedAt_iff' {P S L : Type} (b : Nat) :
    ∀ (bs : RecGlobalType.Branches P S L),
      bs.closedAt b = true ↔ ∀ e ∈ bs.entries, e.2.closedAt b = true
  | .nil => by simp [RecType.Branches.closedAt, RecType.Branches.entries]
  | .cons l h t => by
    simp [RecType.Branches.closedAt, RecType.Branches.entries,
      RecGlobalType.Branches.closedAt_iff' b t]

/-- The entries of a global branch list are guarded exactly when the list is. -/
private theorem RecGlobalType.Branches.guardedAt_iff' {P S L : Type} :
    ∀ (bs : RecGlobalType.Branches P S L),
      bs.guardedAt = true ↔ ∀ e ∈ bs.entries, e.2.guardedAt 0 = true
  | .nil => by simp [RecType.Branches.guardedAt, RecType.Branches.entries]
  | .cons l h t => by
    simp [RecType.Branches.guardedAt, RecType.Branches.entries,
      RecGlobalType.Branches.guardedAt_iff' t]

/-- A global branch list is label-valid exactly when its labels are distinct and its entries
are label-valid. -/
private theorem RecGlobalType.Branches.labelsValid_iff' {P S L : Type} :
    ∀ (bs : RecGlobalType.Branches P S L),
      bs.LabelsValid ↔ bs.labels.Nodup ∧ ∀ e ∈ bs.entries, e.2.LabelsValid
  | .nil => ⟨fun _ => ⟨by simp [RecType.Branches.labels, RecType.Branches.entries],
      by simp [RecType.Branches.entries]⟩, fun _ => .nil⟩
  | .cons l h t => by
    have ih := RecGlobalType.Branches.labelsValid_iff' t
    constructor
    · intro hv
      cases hv with
      | cons hn hh ht =>
        refine ⟨?_, ?_⟩
        · simp only [RecType.Branches.labels, RecType.Branches.entries,
            List.map_cons, List.nodup_cons] at hn ⊢
          exact ⟨hn, (ih.1 ht).1⟩
        · intro e he
          simp only [RecType.Branches.entries, List.mem_cons] at he
          rcases he with rfl | he
          · exact hh
          · exact (ih.1 ht).2 e he
    · rintro ⟨hnd, he⟩
      simp only [RecType.Branches.labels, RecType.Branches.entries, List.map_cons,
        List.nodup_cons] at hnd
      refine .cons hnd.1 (he (l, h) (by simp [RecType.Branches.entries]))
        (ih.2 ⟨hnd.2, fun e h' => he e (by simp [RecType.Branches.entries, h'])⟩)

/-- The entries of a local branch list are closed exactly when the list is. -/
private theorem RecLocalType.Branches.closedAt_iff' {P S L : Type} (b : Nat) :
    ∀ (ts : RecLocalType.Branches P S L),
      ts.closedAt b = true ↔ ∀ e ∈ ts.entries, e.2.closedAt b = true
  | .nil => by simp [RecType.Branches.closedAt, RecType.Branches.entries]
  | .cons l h t => by
    simp [RecType.Branches.closedAt, RecType.Branches.entries,
      RecLocalType.Branches.closedAt_iff' b t]

/-- The entries of a local branch list are guarded exactly when the list is. -/
private theorem RecLocalType.Branches.guardedAt_iff' {P S L : Type} :
    ∀ (ts : RecLocalType.Branches P S L),
      ts.guardedAt = true ↔ ∀ e ∈ ts.entries, e.2.guardedAt 0 = true
  | .nil => by simp [RecType.Branches.guardedAt, RecType.Branches.entries]
  | .cons l h t => by
    simp [RecType.Branches.guardedAt, RecType.Branches.entries,
      RecLocalType.Branches.guardedAt_iff' t]

/-- A local branch list is label-valid exactly when its labels are distinct and its entries
are label-valid. -/
private theorem RecLocalType.Branches.labelsValid_iff' {P S L : Type} :
    ∀ (ts : RecLocalType.Branches P S L),
      ts.LabelsValid ↔ ts.labels.Nodup ∧ ∀ e ∈ ts.entries, e.2.LabelsValid
  | .nil => ⟨fun _ => ⟨by simp [RecType.Branches.labels, RecType.Branches.entries],
      by simp [RecType.Branches.entries]⟩, fun _ => .nil⟩
  | .cons l h t => by
    have ih := RecLocalType.Branches.labelsValid_iff' t
    constructor
    · intro hv
      cases hv with
      | cons hn hh ht =>
        refine ⟨?_, ?_⟩
        · simp only [RecType.Branches.labels, RecType.Branches.entries,
            List.map_cons, List.nodup_cons] at hn ⊢
          exact ⟨hn, (ih.1 ht).1⟩
        · intro e he
          simp only [RecType.Branches.entries, List.mem_cons] at he
          rcases he with rfl | he
          · exact hh
          · exact (ih.1 ht).2 e he
    · rintro ⟨hnd, he⟩
      simp only [RecType.Branches.labels, RecType.Branches.entries, List.map_cons,
        List.nodup_cons] at hnd
      refine .cons hnd.1 (he (l, h) (by simp [RecType.Branches.entries]))
        (ih.2 ⟨hnd.2, fun e h' => he e (by simp [RecType.Branches.entries, h'])⟩)

/-- A global branch list is empty exactly when it has no entries. -/
private theorem RecGlobalType.Branches.eq_nil_iff' {P S L : Type}
    (bs : RecGlobalType.Branches P S L) : bs = .nil ↔ bs.entries = [] := by
  cases bs <;> simp [RecType.Branches.entries]

/-- A local branch list is empty exactly when it has no entries. -/
private theorem RecLocalType.Branches.eq_nil_iff' {P S L : Type}
    (ts : RecLocalType.Branches P S L) : ts = .nil ↔ ts.entries = [] := by
  cases ts <;> simp [RecType.Branches.entries]

/-- Choosing one related local type for each entry of a global branch list. -/
private theorem RecGlobalType.Branches.exists_local' {P S L : Type}
    (Q : L → RecGlobalType P S L → RecLocalType P S L → Prop) :
    ∀ (bs : RecGlobalType.Branches P S L), (∀ e ∈ bs.entries, ∃ T, Q e.1 e.2 T) →
      ∃ ts : RecLocalType.Branches P S L,
        List.Forall₂ (fun x y => x.1 = y.1 ∧ Q x.1 x.2 y.2) bs.entries ts.entries
  | .nil, _ => ⟨.nil, .nil⟩
  | .cons l h t, hQ => by
    obtain ⟨T, hT⟩ := hQ (l, h) (by simp [RecType.Branches.entries])
    obtain ⟨ts, hts⟩ := RecGlobalType.Branches.exists_local' Q t
      (fun e he => hQ e (by simp [RecType.Branches.entries, he]))
    exact ⟨.cons l T ts, .cons ⟨rfl, hT⟩ hts⟩

/-- Choosing one related global type for each entry of a global branch list. -/
private theorem RecGlobalType.Branches.exists_global' {P S L : Type}
    (Q : L → RecGlobalType P S L → RecGlobalType P S L → Prop) :
    ∀ (bs : RecGlobalType.Branches P S L), (∀ e ∈ bs.entries, ∃ G, Q e.1 e.2 G) →
      ∃ bs' : RecGlobalType.Branches P S L,
        List.Forall₂ (fun x y => x.1 = y.1 ∧ Q x.1 x.2 y.2) bs.entries bs'.entries
  | .nil, _ => ⟨.nil, .nil⟩
  | .cons l h t, hQ => by
    obtain ⟨G, hG⟩ := hQ (l, h) (by simp [RecType.Branches.entries])
    obtain ⟨bs', hbs'⟩ := RecGlobalType.Branches.exists_global' Q t
      (fun e he => hQ e (by simp [RecType.Branches.entries, he]))
    exact ⟨.cons l G bs', .cons ⟨rfl, hG⟩ hbs'⟩

/-- Entrywise steps build a branch-list step. -/
private theorem RecGlobalType.Branches.step_of_forall₂' {P S L : Type}
    {ℓ : GlobalType.Label P S L} :
    ∀ (bs bs' : RecGlobalType.Branches P S L),
      List.Forall₂ (fun x y => x.1 = y.1 ∧ (RecGlobalType.Step x.2) ℓ y.2) bs.entries bs'.entries →
        RecGlobalType.Branches.Step bs ℓ bs'
  | .nil, .nil, _ => .nil
  | .nil, .cons _ _ _, h => by simp [RecType.Branches.entries] at h
  | .cons _ _ _, .nil, h => by simp [RecType.Branches.entries] at h
  | .cons l h t, .cons l' h' t', hf => by
    simp only [RecType.Branches.entries, List.forall₂_cons] at hf
    obtain ⟨⟨hl, hs⟩, ht⟩ := hf
    subst hl
    exact .cons hs (RecGlobalType.Branches.step_of_forall₂' t t' ht)

/-! Observation edges -/

/-- Inversion of a global completion edge. -/
private theorem RecGlobalType.obsEdge_done_inv' {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} (h : RecType.ObsEdge G .done G') :
    G.hnf = .end ∧ G' = G := by
  cases h with
  | done h => exact ⟨h, rfl⟩

/-- Inversion of a global choice-head edge. -/
private theorem RecGlobalType.obsEdge_choiceHead_inv' {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} {p q : P}
    (h : RecType.ObsEdge G (RecGlobalType.Obs.choiceHead p q) G') :
    (∃ bs, G.hnf = RecGlobalType.choice p q bs) ∧ G' = G := by
  cases h with
  | choiceHead h => exact ⟨⟨_, h⟩, rfl⟩

/-- Inversion of a local completion edge. -/
private theorem RecLocalType.obsEdge_done_inv' {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} (h : RecType.ObsEdge T .done T') :
    T.hnf = .end ∧ T' = T := by
  cases h with
  | done h => exact ⟨h, rfl⟩

/-- Inversion of a local select-head edge. -/
private theorem RecLocalType.obsEdge_selectHead_inv' {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} {q : P} (h : RecType.ObsEdge T (.selectHead q) T') :
    (∃ ts, T.hnf = .select q ts) ∧ T' = T := by
  cases h with
  | choiceHead h => exact ⟨⟨_, h⟩, rfl⟩

/-- Inversion of a local branch-head edge. -/
private theorem RecLocalType.obsEdge_branchHead_inv' {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} {p : P} (h : RecType.ObsEdge T (.branchHead p) T') :
    (∃ ts, T.hnf = .branch p ts) ∧ T' = T := by
  cases h with
  | choiceHead h => exact ⟨⟨_, h⟩, rfl⟩

/-- Global types whose heads match, with tree-equal continuations, are tree-equal; no
closedness is needed. -/
private theorem RecGlobalType.treeEq_of_headMatch' {P S L : Type} [DecidableEq L]
    {A B : RecGlobalType P S L} (h : RecType.HeadMatch RecType.TreeEq A.hnf B.hnf) :
    A.TreeEq B := by
  refine ⟨fun X Y => X.TreeEq Y ∨ (X = A ∧ Y = B), Or.inr ⟨rfl, rfl⟩, ?_⟩
  intro X Y hr μ
  rcases hr with hXY | ⟨rfl, rfl⟩
  · exact ⟨fun X' hX => (_root_.Cslib.LTS.Bisimilarity.follow_fst hXY hX).imp
      fun _ h => ⟨h.1, Or.inl h.2⟩, fun Y' hY => (_root_.Cslib.LTS.Bisimilarity.follow_snd hXY
      hY).imp fun _ h => ⟨h.1, Or.inl h.2⟩⟩
  generalize ha : X.hnf = a at h
  generalize hb : Y.hnf = b at h
  cases h with
  | done =>
    constructor
    · intro X' hX
      have hX' : RecType.ObsEdge X μ X' := hX
      cases hX' with
      | done _ => exact ⟨Y, RecType.ObsEdge.done hb, Or.inr ⟨rfl, rfl⟩⟩
      | act h1 => rw [ha] at h1; cases h1
      | choiceHead h1 => rw [ha] at h1; cases h1
      | choice h1 _ => rw [ha] at h1; cases h1
    · intro Y' hY
      have hY' : RecType.ObsEdge Y μ Y' := hY
      cases hY' with
      | done _ => exact ⟨X, RecType.ObsEdge.done ha, Or.inr ⟨rfl, rfl⟩⟩
      | act h1 => rw [hb] at h1; cases h1
      | choiceHead h1 => rw [hb] at h1; cases h1
      | choice h1 _ => rw [hb] at h1; cases h1
  | @act _ n n' hn =>
    constructor
    · intro X' hX
      have hX' : RecType.ObsEdge X μ X' := hX
      cases hX' with
      | done h1 => rw [ha] at h1; cases h1
      | act h1 =>
        rw [ha] at h1
        cases h1
        exact ⟨n', RecType.ObsEdge.act hb, Or.inl hn⟩
      | choiceHead h1 => rw [ha] at h1; cases h1
      | choice h1 _ => rw [ha] at h1; cases h1
    · intro Y' hY
      have hY' : RecType.ObsEdge Y μ Y' := hY
      cases hY' with
      | done h1 => rw [hb] at h1; cases h1
      | act h1 =>
        rw [hb] at h1
        cases h1
        exact ⟨n, RecType.ObsEdge.act ha, Or.inl hn⟩
      | choiceHead h1 => rw [hb] at h1; cases h1
      | choice h1 _ => rw [hb] at h1; cases h1
  | @choice _ bs bs' hl hc =>
    constructor
    · intro X' hX
      have hX' : RecType.ObsEdge X μ X' := hX
      cases hX' with
      | done h1 => rw [ha] at h1; cases h1
      | act h1 => rw [ha] at h1; cases h1
      | choiceHead h1 =>
        rw [ha] at h1
        cases h1
        exact ⟨Y, RecType.ObsEdge.choiceHead hb, Or.inr ⟨rfl, rfl⟩⟩
      | @choice next _ _ l h1 h2 =>
        rw [ha] at h1
        cases h1
        obtain ⟨v, hv⟩ := (RecGlobalType.Branches.mem_labels_iff bs' l).1
          ((hl l).1 ((RecGlobalType.Branches.mem_labels_iff bs l).2 ⟨_, h2⟩))
        exact ⟨v, RecType.ObsEdge.choice hb hv, Or.inl (hc l _ v h2 hv)⟩
    · intro Y' hY
      have hY' : RecType.ObsEdge Y μ Y' := hY
      cases hY' with
      | done h1 => rw [hb] at h1; cases h1
      | act h1 => rw [hb] at h1; cases h1
      | choiceHead h1 =>
        rw [hb] at h1
        cases h1
        exact ⟨X, RecType.ObsEdge.choiceHead ha, Or.inr ⟨rfl, rfl⟩⟩
      | @choice next _ _ l h1 h2 =>
        rw [hb] at h1
        cases h1
        obtain ⟨v, hv⟩ := (RecGlobalType.Branches.mem_labels_iff bs l).1
          ((hl l).2 ((RecGlobalType.Branches.mem_labels_iff bs' l).2 ⟨_, h2⟩))
        exact ⟨v, RecType.ObsEdge.choice ha hv, Or.inl (hc l v _ hv h2)⟩

/-- Local types whose heads match, with tree-equal continuations, are tree-equal; no
closedness is needed. -/
private theorem RecLocalType.treeEq_of_headMatch' {P S L : Type} [DecidableEq L]
    {A B : RecLocalType P S L} (h : RecType.HeadMatch RecType.TreeEq A.hnf B.hnf) :
    A.TreeEq B := by
  refine ⟨fun X Y => X.TreeEq Y ∨ (X = A ∧ Y = B), Or.inr ⟨rfl, rfl⟩, ?_⟩
  intro X Y hr μ
  rcases hr with hXY | ⟨rfl, rfl⟩
  · exact ⟨fun X' hX => (_root_.Cslib.LTS.Bisimilarity.follow_fst hXY hX).imp
      fun _ h => ⟨h.1, Or.inl h.2⟩, fun Y' hY => (_root_.Cslib.LTS.Bisimilarity.follow_snd hXY
      hY).imp fun _ h => ⟨h.1, Or.inl h.2⟩⟩
  generalize ha : X.hnf = a at h
  generalize hb : Y.hnf = b at h
  cases h with
  | done =>
    constructor
    · intro X' hX
      have hX' : RecType.ObsEdge X μ X' := hX
      cases hX' with
      | done _ => exact ⟨Y, RecType.ObsEdge.done hb, Or.inr ⟨rfl, rfl⟩⟩
      | act h1 => rw [ha] at h1; cases h1
      | choiceHead h1 => rw [ha] at h1; cases h1
      | choice h1 _ => rw [ha] at h1; cases h1
    · intro Y' hY
      have hY' : RecType.ObsEdge Y μ Y' := hY
      cases hY' with
      | done _ => exact ⟨X, RecType.ObsEdge.done ha, Or.inr ⟨rfl, rfl⟩⟩
      | act h1 => rw [hb] at h1; cases h1
      | choiceHead h1 => rw [hb] at h1; cases h1
      | choice h1 _ => rw [hb] at h1; cases h1
  | @act _ n n' hn =>
    constructor
    · intro X' hX
      have hX' : RecType.ObsEdge X μ X' := hX
      cases hX' with
      | done h1 => rw [ha] at h1; cases h1
      | act h1 =>
        rw [ha] at h1
        cases h1
        exact ⟨n', RecType.ObsEdge.act hb, Or.inl hn⟩
      | choiceHead h1 => rw [ha] at h1; cases h1
      | choice h1 _ => rw [ha] at h1; cases h1
    · intro Y' hY
      have hY' : RecType.ObsEdge Y μ Y' := hY
      cases hY' with
      | done h1 => rw [hb] at h1; cases h1
      | act h1 =>
        rw [hb] at h1
        cases h1
        exact ⟨n, RecType.ObsEdge.act ha, Or.inl hn⟩
      | choiceHead h1 => rw [hb] at h1; cases h1
      | choice h1 _ => rw [hb] at h1; cases h1
  | @choice _ ts ts' hl hc =>
    constructor
    · intro X' hX
      have hX' : RecType.ObsEdge X μ X' := hX
      cases hX' with
      | done h1 => rw [ha] at h1; cases h1
      | act h1 => rw [ha] at h1; cases h1
      | choiceHead h1 =>
        rw [ha] at h1
        cases h1
        exact ⟨Y, RecType.ObsEdge.choiceHead hb, Or.inr ⟨rfl, rfl⟩⟩
      | @choice next _ _ l h1 h2 =>
        rw [ha] at h1
        cases h1
        obtain ⟨v, hv⟩ := (RecLocalType.Branches.mem_labels_iff ts' l).1
          ((hl l).1 ((RecLocalType.Branches.mem_labels_iff ts l).2 ⟨_, h2⟩))
        exact ⟨v, RecType.ObsEdge.choice hb hv, Or.inl (hc l _ v h2 hv)⟩
    · intro Y' hY
      have hY' : RecType.ObsEdge Y μ Y' := hY
      cases hY' with
      | done h1 => rw [hb] at h1; cases h1
      | act h1 => rw [hb] at h1; cases h1
      | choiceHead h1 =>
        rw [hb] at h1
        cases h1
        exact ⟨X, RecType.ObsEdge.choiceHead ha, Or.inr ⟨rfl, rfl⟩⟩
      | @choice next _ _ l h1 h2 =>
        rw [hb] at h1
        cases h1
        obtain ⟨v, hv⟩ := (RecLocalType.Branches.mem_labels_iff ts l).1
          ((hl l).2 ((RecLocalType.Branches.mem_labels_iff ts' l).2 ⟨_, h2⟩))
        exact ⟨v, RecType.ObsEdge.choice ha hv, Or.inl (hc l v _ hv h2)⟩

/-- Induction on global steps, with the branch-list part as an entrywise relation carrying
the motive. -/
private theorem RecGlobalType.Step.induct' {P S L : Type}
    (M : RecGlobalType P S L → GlobalType.Label P S L → RecGlobalType P S L → Prop)
    (msg : ∀ {p q : P} {u : S} {n : RecGlobalType P S L}, M (.msg p q u n) (.msg p q u) n)
    (choice : ∀ {p q : P} {bs : RecGlobalType.Branches P S L} {l : L} {n : RecGlobalType P S L},
      (l, n) ∈ bs.entries → M (.choice p q bs) (.choice p q l) n)
    (msgCongr : ∀ {p q : P} {u : S} {n n' : RecGlobalType P S L} {ℓ : GlobalType.Label P S L},
      n.Step ℓ n' → M n ℓ n' → p ≠ ℓ.sender → p ≠ ℓ.receiver → q ≠ ℓ.sender →
        q ≠ ℓ.receiver → M (.msg p q u n) ℓ (.msg p q u n'))
    (choiceCongr : ∀ {p q : P} {bs bs' : RecGlobalType.Branches P S L}
      {ℓ : GlobalType.Label P S L},
      List.Forall₂ (fun x y => x.1 = y.1 ∧ (RecGlobalType.Step x.2) ℓ y.2 ∧ M x.2 ℓ y.2) bs.entries
        bs'.entries → bs ≠ .nil → p ≠ ℓ.sender → p ≠ ℓ.receiver → q ≠ ℓ.sender →
        q ≠ ℓ.receiver → M (.choice p q bs) ℓ (.choice p q bs'))
    (mu : ∀ {b n : RecGlobalType P S L} {ℓ : GlobalType.Label P S L},
      RecGlobalType.Step (RecGlobalType.mu b).unfold ℓ n → M (RecGlobalType.mu b).unfold ℓ n →
        M (.mu b) ℓ n)
    {G G' : RecGlobalType P S L} {ℓ : GlobalType.Label P S L} (h : G.Step ℓ G') :
    M G ℓ G' := by
  refine RecGlobalType.Step.rec (motive_1 := fun G ℓ G' _ => M G ℓ G')
    (motive_2 := fun bs ℓ bs' _ => List.Forall₂
      (fun x y => x.1 = y.1 ∧ (RecGlobalType.Step x.2) ℓ y.2 ∧ M x.2 ℓ y.2) bs.entries bs'.entries)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros
    exact msg
  · intro _ _ _ _ _ hm
    exact choice hm
  · intro _ _ _ _ _ _ hs h1 h2 h3 h4 ih
    exact msgCongr hs ih h1 h2 h3 h4
  · intro _ _ _ _ _ _ hne h1 h2 h3 h4 ih
    exact choiceCongr ih hne h1 h2 h3 h4
  · intro _ _ _ hs ih
    exact mu hs ih
  · intro _
    exact .nil
  · intro _ _ _ _ _ _ hh _ ih1 ih2
    exact .cons ⟨rfl, hh, ih1⟩ ih2

/-- A branch-list step relates the entries of both lists one to one, keeping labels. -/
private theorem RecGlobalType.Branches.Step.forall₂' {P S L : Type}
    {ℓ : GlobalType.Label P S L} :
    ∀ {bs bs' : RecGlobalType.Branches P S L}, RecGlobalType.Branches.Step bs ℓ bs' →
      List.Forall₂ (fun x y => x.1 = y.1 ∧ (RecGlobalType.Step x.2) ℓ y.2) bs.entries bs'.entries
  | _, _, .nil => .nil
  | _, _, .cons hh ht => .cons ⟨rfl, hh⟩ (RecGlobalType.Branches.Step.forall₂' ht)

/-- Global steps keep types closed, guarded and label-valid. -/
private theorem RecGlobalType.Step.good' {P S L : Type} {G G' : RecGlobalType P S L}
    {ℓ : GlobalType.Label P S L} (h : G.Step ℓ G') :
    G.Closed → G.Guarded → G.LabelsValid → G'.Closed ∧ G'.Guarded ∧ G'.LabelsValid := by
  refine RecGlobalType.Step.induct'
    (M := fun G _ G' => G.Closed → G.Guarded → G.LabelsValid →
      G'.Closed ∧ G'.Guarded ∧ G'.LabelsValid) ?_ ?_ ?_ ?_ ?_ h
  · intro p q u n hc hg hl
    cases hl with
    | act h => exact ⟨hc, hg, h⟩
  · intro p q bs l n hm hc hg hl
    cases hl with
    | choice _ hb =>
      exact ⟨(RecGlobalType.Branches.closedAt_iff' 0 bs).1 hc _ hm,
        (RecGlobalType.Branches.guardedAt_iff' bs).1 hg _ hm,
        ((RecGlobalType.Branches.labelsValid_iff' bs).1 hb).2 _ hm⟩
  · intro p q u n n' ℓ _ ih _ _ _ _ hc hg hl
    cases hl with
    | act h =>
      obtain ⟨h1, h2, h3⟩ := ih hc hg h
      exact ⟨h1, h2, .act h3⟩
  · intro p q bs bs' ℓ hF hne _ _ _ _ hc hg hl
    cases hl with
    | choice _ hb =>
      have hbc := (RecGlobalType.Branches.closedAt_iff' 0 bs).1 hc
      have hbg := (RecGlobalType.Branches.guardedAt_iff' bs).1 hg
      have hbl := (RecGlobalType.Branches.labelsValid_iff' bs).1 hb
      have hgood : ∀ y ∈ bs'.entries, y.2.Closed ∧ y.2.Guarded ∧ y.2.LabelsValid := by
        intro y hy
        obtain ⟨x, hx, -, -, hM⟩ := exists_of_forall₂_rev hF y hy
        exact hM (hbc x hx) (hbg x hx) (hbl.2 x hx)
      have hlab : bs.labels = bs'.labels := map_fst_of_forall₂' hF
      refine ⟨(RecGlobalType.Branches.closedAt_iff' 0 bs').2 fun y hy => (hgood y hy).1,
        (RecGlobalType.Branches.guardedAt_iff' bs').2 fun y hy => (hgood y hy).2.1, .choice ?_
        ((RecGlobalType.Branches.labelsValid_iff' bs').2
          ⟨hlab ▸ hbl.1, fun y hy => (hgood y hy).2.2⟩)⟩
      intro h0
      apply hne
      rw [RecGlobalType.Branches.eq_nil_iff'] at h0 ⊢
      rw [h0] at hF
      exact List.forall₂_nil_right_iff.1 hF
  · intro b n ℓ _ ih hc hg hl
    exact ih (RecGlobalType.closed_unfold hc) (RecGlobalType.guarded_unfold hc hg)
      (RecGlobalType.labelsValid_unfold hl)

/-- Tree-equal global types with choice heads have corresponding choice successors. -/
private theorem RecGlobalType.choice_lookup_of_treeEq' {P S L : Type} [DecidableEq L]
    {G H A : RecGlobalType P S L} {p q : P} {bs bsH : RecGlobalType.Branches P S L} {l : L}
    (hGH : G.TreeEq H) (hG : G.hnf = RecGlobalType.choice p q bs)
    (hH : H.hnf = RecGlobalType.choice p q bsH)
    (hA : bs.lookup l = some A) : ∃ B, bsH.lookup l = some B ∧ A.TreeEq B := by
  obtain ⟨B, hE, hT⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hGH
    (RecType.ObsEdge.choice hG hA)
  obtain ⟨bs0, h1, h2⟩ := RecGlobalType.obsEdge_choice_inv hE
  rw [hH] at h1
  cases h1
  exact ⟨B, h2, hT⟩

/-- Global steps are transported along regular-tree equality: a step of a closed, guarded,
label-valid type is matched by every tree-equal label-valid type, with tree-equal targets. -/
theorem RecGlobalType.Step.treeEq_transport {P S L : Type} [DecidableEq L]
    {G G' H : RecGlobalType P S L} {ℓ : GlobalType.Label P S L} (hc : G.Closed)
    (hg : G.Guarded) (hl : G.LabelsValid) (hl' : H.LabelsValid) (hGH : G.TreeEq H)
    (hs : G.Step ℓ G') : ∃ H', H.Step ℓ H' ∧ G'.TreeEq H' := by
  refine RecGlobalType.Step.induct'
    (M := fun G ℓ G' => G.Closed → G.Guarded → G.LabelsValid → ∀ {H : RecGlobalType P S L},
      H.LabelsValid → G.TreeEq H → ∃ H', H.Step ℓ H' ∧ G'.TreeEq H') ?_ ?_ ?_ ?_ ?_ hs hc hg hl
    hl' hGH
  · intro p q u n _ _ _ H _ hGH
    obtain ⟨H', hE, hT⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hGH
      (RecType.ObsEdge.act (RecGlobalType.hnf_msg' p q u n))
    have h1 := RecGlobalType.obsEdge_msg_inv hE
    exact ⟨H', RecGlobalType.Step.of_hnf (by rw [h1]; exact .msg), hT⟩
  · intro p q bs l n hm _ _ hl H _ hGH
    cases hl with
    | choice _ hb =>
      have hlook : bs.lookup l = some n := by
        rw [RecGlobalType.Branches.lookup_eq']
        exact lookup_eq_some_of_mem_of_nodup
          ((RecGlobalType.Branches.labelsValid_iff' bs).1 hb).1 hm
      obtain ⟨H', hE, hT⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hGH
        (RecType.ObsEdge.choice (RecGlobalType.hnf_choice' p q bs) hlook)
      obtain ⟨bsH, h1, h2⟩ := RecGlobalType.obsEdge_choice_inv hE
      have hm' : (l, H') ∈ bsH.entries := lookup_mem' l _ _
        (by rw [← RecGlobalType.Branches.lookup_eq']; exact h2)
      exact ⟨H', RecGlobalType.Step.of_hnf (by rw [h1]; exact .choice hm'), hT⟩
  · intro p q u n n' ℓ _ ih h1 h2 h3 h4 hc hg hl H hl' hGH
    obtain ⟨H₁, hE, hT⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hGH
      (RecType.ObsEdge.act (RecGlobalType.hnf_msg' p q u n))
    have hH := RecGlobalType.obsEdge_msg_inv hE
    have hlH := RecGlobalType.labelsValid_hnf hl'
    rw [hH] at hlH
    cases hlH with
    | act hlH₁ =>
      cases hl with
      | act hln =>
        obtain ⟨H₁', hs₁, hT₁⟩ := ih hc hg hln hlH₁ hT
        refine ⟨.msg p q u H₁', RecGlobalType.Step.of_hnf
          (by rw [hH]; exact .msgCongr hs₁ h1 h2 h3 h4), ?_⟩
        apply RecGlobalType.treeEq_of_headMatch'
        rw [RecGlobalType.hnf_msg', RecGlobalType.hnf_msg']
        exact .act hT₁
  · intro p q bs bs' ℓ hF _ h1 h2 h3 h4 hc hg hl H hl' hGH
    cases hl with
    | choice _ hb =>
      have hbc := (RecGlobalType.Branches.closedAt_iff' 0 bs).1 hc
      have hbg := (RecGlobalType.Branches.guardedAt_iff' bs).1 hg
      have hbl := (RecGlobalType.Branches.labelsValid_iff' bs).1 hb
      obtain ⟨H0, hE, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hGH
        (RecType.ObsEdge.choiceHead (RecGlobalType.hnf_choice' p q bs))
      obtain ⟨⟨bsH, hH⟩, -⟩ := RecGlobalType.obsEdge_choiceHead_inv' hE
      have hlH := RecGlobalType.labelsValid_hnf hl'
      rw [hH] at hlH
      cases hlH with
      | choice hneH hbH =>
        have hbHl := (RecGlobalType.Branches.labelsValid_iff' bsH).1 hbH
        have hfwd : ∀ l A, bs.lookup l = some A → ∃ B, bsH.lookup l = some B ∧ A.TreeEq B :=
          fun l A hA => RecGlobalType.choice_lookup_of_treeEq' hGH
            (RecGlobalType.hnf_choice' p q bs) hH hA
        have hbwd : ∀ l B, bsH.lookup l = some B → ∃ A, bs.lookup l = some A ∧ A.TreeEq B :=
          fun l B hB => (RecGlobalType.choice_lookup_of_treeEq' hGH.symm hH
            (RecGlobalType.hnf_choice' p q bs) hB).imp fun _ h => ⟨h.1, h.2.symm⟩
        obtain ⟨bsH', hF'⟩ := RecGlobalType.Branches.exists_global'
          (fun l B B' => B.Step ℓ B' ∧ ∀ A', bs'.lookup l = some A' → A'.TreeEq B') bsH
          (by
            intro e he
            have heB : bsH.lookup e.1 = some e.2 := by
              rw [RecGlobalType.Branches.lookup_eq']
              exact lookup_eq_some_of_mem_of_nodup hbHl.1 he
            obtain ⟨A, hA, hAB⟩ := hbwd _ _ heB
            have hA' : List.lookup e.1 bs.entries = some A := by
              rw [← RecGlobalType.Branches.lookup_eq']; exact hA
            obtain ⟨A', hA'', hsA, hMA⟩ := labelLookup_forall₂ e.1 hF A hA'
            have hmA := lookup_mem' e.1 _ _ hA'
            obtain ⟨B', hsB, hT⟩ := hMA (hbc _ hmA) (hbg _ hmA) (hbl.2 _ hmA)
              (hbHl.2 _ he) hAB
            refine ⟨B', hsB, fun A'' hA''' => ?_⟩
            rw [RecGlobalType.Branches.lookup_eq', hA''] at hA'''
            cases hA'''
            exact hT)
        have hstep : RecGlobalType.Branches.Step bsH ℓ bsH' :=
          RecGlobalType.Branches.step_of_forall₂' bsH bsH'
            (hF'.imp fun _ _ h => ⟨h.1, h.2.1⟩)
        refine ⟨.choice p q bsH', RecGlobalType.Step.of_hnf
          (by rw [hH]; exact .choiceCongr hstep hneH h1 h2 h3 h4), ?_⟩
        apply RecGlobalType.treeEq_of_headMatch'
        rw [RecGlobalType.hnf_choice', RecGlobalType.hnf_choice']
        refine .choice (fun l => ?_) (fun l A' B' hA' hB' => ?_)
        · have e1 : bs.labels = bs'.labels := map_fst_of_forall₂' hF
          have e2 : bsH.labels = bsH'.labels := map_fst_of_forall₂' hF'
          rw [← e1, ← e2, RecGlobalType.Branches.mem_labels_iff,
            RecGlobalType.Branches.mem_labels_iff]
          exact ⟨fun ⟨A, hA⟩ => (hfwd l A hA).imp fun _ h => h.1,
            fun ⟨B, hB⟩ => (hbwd l B hB).imp fun _ h => h.1⟩
        · rw [RecGlobalType.Branches.lookup_eq'] at hB'
          obtain ⟨B, -, -, hQ⟩ := labelLookup_forall₂_rev l hF' B' hB'
          exact hQ A' hA'
  · intro b n ℓ _ ih hc hg hl H hl' hGH
    exact ih (RecGlobalType.closed_unfold hc) (RecGlobalType.guarded_unfold hc hg)
      (RecGlobalType.labelsValid_unfold hl) hl'
      ((RecGlobalType.treeEq_unfold hc hg).symm.trans hGH)

/-- Local steps are transported along regular-tree equality: a step of a closed, guarded,
label-valid local type is matched by every tree-equal local type, with tree-equal targets. -/
theorem RecLocalType.Step.treeEq_transport {P S L : Type} [DecidableEq L]
    {T T' U : RecLocalType P S L} {a : LocalType.Action P S L} (hc : T.Closed)
    (hg : T.Guarded) (hl : T.LabelsValid) (hTU : T.TreeEq U) (hs : T.Step a T') :
    ∃ U', U.Step a U' ∧ T'.TreeEq U' := by
  induction hs generalizing U with
  | @send q u n =>
    obtain ⟨U', hE, hT⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hTU
      (RecType.ObsEdge.act (RecLocalType.hnf_send' q u n))
    have h1 := RecLocalType.obsEdge_send_inv hE
    exact ⟨U', RecLocalType.Step.of_hnf (by rw [h1]; exact .send), hT⟩
  | @recv p u n =>
    obtain ⟨U', hE, hT⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hTU
      (RecType.ObsEdge.act (RecLocalType.hnf_recv' p u n))
    have h1 := RecLocalType.obsEdge_recv_inv hE
    exact ⟨U', RecLocalType.Step.of_hnf (by rw [h1]; exact .recv), hT⟩
  | @select q ts l n hm =>
    cases hl with
    | choice _ hb =>
      have hlook : ts.lookup l = some n := by
        rw [RecLocalType.Branches.lookup_eq']
        exact lookup_eq_some_of_mem_of_nodup ((RecLocalType.Branches.labelsValid_iff' ts).1 hb).1 hm
      obtain ⟨U', hE, hT⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hTU
        (RecType.ObsEdge.choice (RecLocalType.hnf_select' q ts) hlook)
      obtain ⟨tsU, h1, h2⟩ := RecLocalType.obsEdge_select_inv hE
      have hm' : (l, U') ∈ tsU.entries := lookup_mem' l _ _
        (by rw [← RecLocalType.Branches.lookup_eq']; exact h2)
      exact ⟨U', RecLocalType.Step.of_hnf (by rw [h1]; exact .select hm'), hT⟩
  | @branch p ts l n hm =>
    cases hl with
    | choice _ hb =>
      have hlook : ts.lookup l = some n := by
        rw [RecLocalType.Branches.lookup_eq']
        exact lookup_eq_some_of_mem_of_nodup ((RecLocalType.Branches.labelsValid_iff' ts).1 hb).1 hm
      obtain ⟨U', hE, hT⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hTU
        (RecType.ObsEdge.choice (RecLocalType.hnf_branch' p ts) hlook)
      obtain ⟨tsU, h1, h2⟩ := RecLocalType.obsEdge_branch_inv hE
      have hm' : (l, U') ∈ tsU.entries := lookup_mem' l _ _
        (by rw [← RecLocalType.Branches.lookup_eq']; exact h2)
      exact ⟨U', RecLocalType.Step.of_hnf (by rw [h1]; exact .branch hm'), hT⟩
  | mu _ ih =>
    exact ih (RecLocalType.closed_unfold hc) (RecLocalType.guarded_unfold hc hg)
      (RecLocalType.labelsValid_unfold hl) ((RecLocalType.treeEq_unfold hc hg).symm.trans hTU)

/-- Local steps of a label-valid type are unique up to regular-tree equality: two steps by
one action reach tree-equal targets. -/
theorem RecLocalType.Step.treeEq_unique {P S L : Type} [DecidableEq L]
    {T T₁ T₂ : RecLocalType P S L} {a : LocalType.Action P S L} (hl : T.LabelsValid)
    (h₁ : T.Step a T₁) (h₂ : T.Step a T₂) : T₁.TreeEq T₂ := by
  induction h₁ generalizing T₂ with
  | send =>
    cases h₂
    exact RecType.TreeEq.refl _
  | recv =>
    cases h₂
    exact RecType.TreeEq.refl _
  | @select q ts l n hm =>
    cases h₂ with
    | select hm' =>
      cases hl with
      | choice _ hb =>
        have hnd := ((RecLocalType.Branches.labelsValid_iff' ts).1 hb).1
        have e1 := lookup_eq_some_of_mem_of_nodup hnd hm
        rw [lookup_eq_some_of_mem_of_nodup hnd hm'] at e1
        cases e1
        exact RecType.TreeEq.refl _
  | @branch p ts l n hm =>
    cases h₂ with
    | branch hm' =>
      cases hl with
      | choice _ hb =>
        have hnd := ((RecLocalType.Branches.labelsValid_iff' ts).1 hb).1
        have e1 := lookup_eq_some_of_mem_of_nodup hnd hm
        rw [lookup_eq_some_of_mem_of_nodup hnd hm'] at e1
        cases e1
        exact RecType.TreeEq.refl _
  | mu _ ih =>
    cases h₂ with
    | mu h₂ => exact ih (RecLocalType.labelsValid_unfold hl) h₂

/-! ## Well-formedness and projection -/

/-- A projection has a projection layer over the projection relation. -/
private theorem RecGlobalType.Projects.layer' {P S L : Type} [DecidableEq L] {r : P}
    {G : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.Projects r G T) :
    RecGlobalType.ProjLeaf (RecGlobalType.Projects r) r G T := by
  obtain ⟨R, hRG, hR⟩ := h
  exact RecGlobalType.ProjLeaf.mono (fun A B hAB => ⟨R, hAB, hR⟩) (hR G T hRG)

/-- A projection layer over the projection relation is a projection. -/
private theorem RecGlobalType.Projects.of_layer' {P S L : Type} [DecidableEq L] {r : P}
    {G : RecGlobalType P S L} {T : RecLocalType P S L}
    (h : RecGlobalType.ProjLeaf (RecGlobalType.Projects r) r G T) :
    RecGlobalType.Projects r G T := by
  refine ⟨fun A B => RecGlobalType.Projects r A B ∨ (A = G ∧ B = T), Or.inr ⟨rfl, rfl⟩,
    fun A B hAB => ?_⟩
  rcases hAB with hAB | ⟨rfl, rfl⟩
  · exact RecGlobalType.ProjLeaf.mono (fun _ _ h => Or.inl h) hAB.layer'
  · exact RecGlobalType.ProjLeaf.mono (fun _ _ h => Or.inl h) h

/-- A role dormant at a message is dormant at its continuation. -/
private theorem RecGlobalType.dormant_msg_cont' {P S L : Type} [DecidableEq L] {r p q : P}
    {u : S} {n : RecGlobalType P S L} (hd : (RecGlobalType.msg p q u n).Dormant r) :
    n.Dormant r := by
  rintro ⟨X, ⟨μs, hm⟩, hX⟩
  exact hd ⟨X, ⟨RecGlobalType.Obs.msg p q u :: μs,
    .stepL (RecType.ObsEdge.act (RecGlobalType.hnf_msg' p q u n)) hm⟩, hX⟩

/-- A role dormant at a choice is dormant at each of its branches. -/
private theorem RecGlobalType.dormant_choice_cont' {P S L : Type} [DecidableEq L] {r p q : P}
    {bs : RecGlobalType.Branches P S L} {l : L} {n : RecGlobalType P S L}
    (hd : (RecGlobalType.choice p q bs).Dormant r) (hl : bs.lookup l = some n) :
    n.Dormant r := by
  rintro ⟨X, ⟨μs, hm⟩, hX⟩
  exact hd ⟨X, ⟨RecGlobalType.Obs.choice p q l :: μs,
    .stepL (RecType.ObsEdge.choice (RecGlobalType.hnf_choice' p q bs) hl) hm⟩, hX⟩

/-- A send layer of a projection. -/
private theorem RecGlobalType.projects_send' {P S L : Type} [DecidableEq L] {r q : P} {u : S}
    {n : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.Projects r n T)
    (hq : q ≠ r) : RecGlobalType.Projects r (.msg r q u n) (.send q u T) :=
  RecGlobalType.Projects.of_layer'
    (.send (RecGlobalType.hnf_msg' r q u n) hq (RecLocalType.hnf_send' q u T) h)

/-- A receive layer of a projection. -/
private theorem RecGlobalType.projects_recv' {P S L : Type} [DecidableEq L] {r p : P} {u : S}
    {n : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.Projects r n T)
    (hp : p ≠ r) : RecGlobalType.Projects r (.msg p r u n) (.recv p u T) :=
  RecGlobalType.Projects.of_layer'
    (.recv (RecGlobalType.hnf_msg' p r u n) hp (RecLocalType.hnf_recv' p u T) h)

/-- A select layer of a projection. -/
private theorem RecGlobalType.projects_select' {P S L : Type} [DecidableEq L] {r q : P}
    {bs : RecGlobalType.Branches P S L} {ts : RecLocalType.Branches P S L} (hq : q ≠ r)
    (hl : ∀ l, l ∈ bs.labels ↔ l ∈ ts.labels)
    (hc : ∀ l A B, bs.lookup l = some A → ts.lookup l = some B →
      RecGlobalType.Projects r A B) :
    RecGlobalType.Projects r (.choice r q bs) (.select q ts) :=
  RecGlobalType.Projects.of_layer'
    (.select (RecGlobalType.hnf_choice' r q bs) hq (RecLocalType.hnf_select' q ts) hl hc)

/-- A branch layer of a projection. -/
private theorem RecGlobalType.projects_branch' {P S L : Type} [DecidableEq L] {r p : P}
    {bs : RecGlobalType.Branches P S L} {ts : RecLocalType.Branches P S L} (hp : p ≠ r)
    (hl : ∀ l, l ∈ bs.labels ↔ l ∈ ts.labels)
    (hc : ∀ l A B, bs.lookup l = some A → ts.lookup l = some B →
      RecGlobalType.Projects r A B) :
    RecGlobalType.Projects r (.choice p r bs) (.branch p ts) :=
  RecGlobalType.Projects.of_layer'
    (.branch (RecGlobalType.hnf_choice' p r bs) hp (RecLocalType.hnf_branch' p ts) hl hc)

/-- A message that does not involve `r` keeps the projection of its continuation. -/
private theorem RecGlobalType.projects_silentMsg' {P S L : Type} [DecidableEq L] {r p q : P}
    {u : S} {n : RecGlobalType P S L} {T : RecLocalType P S L}
    (h : RecGlobalType.Projects r n T) (hp : r ≠ p) (hq : r ≠ q) :
    RecGlobalType.Projects r (.msg p q u n) T := by
  by_cases hd : (RecGlobalType.msg p q u n).Dormant r
  · exact RecGlobalType.Projects.of_layer'
      (.dormant hd (h.inv_dormant (RecGlobalType.dormant_msg_cont' hd)))
  · exact RecGlobalType.Projects.of_layer'
      (.silentMsg (RecGlobalType.hnf_msg' p q u n) hp hq hd h.layer')

/-- A choice that does not involve `r` has every projection shared by all its branches. -/
private theorem RecGlobalType.projects_silentChoice' {P S L : Type} [DecidableEq L]
    {r p q : P} {bs : RecGlobalType.Branches P S L} {T : RecLocalType P S L}
    (h : ∀ e ∈ bs.entries, RecGlobalType.Projects r e.2 T) (hne : bs ≠ .nil) (hp : r ≠ p)
    (hq : r ≠ q) : RecGlobalType.Projects r (.choice p q bs) T := by
  by_cases hd : (RecGlobalType.choice p q bs).Dormant r
  · cases bs with
    | nil => exact absurd rfl hne
    | cons l0 h0 t0 =>
      have hl : (RecGlobalType.Branches.cons l0 h0 t0).lookup l0 = some h0 := by
        simp [RecType.Branches.lookup]
      exact RecGlobalType.Projects.of_layer' (.dormant hd
        ((h (l0, h0) (by simp [RecType.Branches.entries])).inv_dormant
          (RecGlobalType.dormant_choice_cont' hd hl)))
  · exact RecGlobalType.Projects.of_layer'
      (.silentChoice (RecGlobalType.hnf_choice' p q bs) hp hq hd hne
        fun l G_l hm => (h (l, G_l) hm).layer')

/-- A projectable sender of a message is not its receiver. -/
private theorem RecGlobalType.ne_of_projectable_msg' {P S L : Type} [DecidableEq L] {p q : P}
    {u : S} {n : RecGlobalType P S L} (h : RecGlobalType.Projectable p (.msg p q u n)) :
    p ≠ q := by
  rintro rfl
  exact RecGlobalType.not_projectable_of_self
    (_root_.Cslib.LTS.CanReach.refl RecGlobalType.obsLTS (.msg p p u n)) (Or.inl ⟨u, n, rfl⟩) h

/-- A projectable sender of a choice is not its receiver. -/
private theorem RecGlobalType.ne_of_projectable_choice' {P S L : Type} [DecidableEq L]
    {p q : P} {bs : RecGlobalType.Branches P S L}
    (h : RecGlobalType.Projectable p (.choice p q bs)) : p ≠ q := by
  rintro rfl
  exact RecGlobalType.not_projectable_of_self
    (_root_.Cslib.LTS.CanReach.refl RecGlobalType.obsLTS (RecGlobalType.choice p p bs))
    (Or.inr ⟨bs, rfl⟩) h

/-- A message projectable onto every role has a continuation projectable onto every role. -/
private theorem RecGlobalType.projectable_msg_cont' {P S L : Type} [DecidableEq L] {p q : P}
    {u : S} {n : RecGlobalType P S L} (h : ∀ r, RecGlobalType.Projectable r (.msg p q u n))
    (r : P) : RecGlobalType.Projectable r n := by
  classical
  have hpq := RecGlobalType.ne_of_projectable_msg' (h p)
  obtain ⟨T, hT⟩ := h r
  by_cases hrp : r = p
  · subst hrp
    obtain ⟨T', -, hT'⟩ := hT.inv_send (RecGlobalType.hnf_msg' r q u n) (Ne.symm hpq)
    exact ⟨T', hT'⟩
  · by_cases hrq : r = q
    · subst hrq
      obtain ⟨T', -, hT'⟩ := hT.inv_recv (RecGlobalType.hnf_msg' p r u n) hpq
      exact ⟨T', hT'⟩
    · exact ⟨T, hT.inv_silentMsg (RecGlobalType.hnf_msg' p q u n) hrp hrq⟩

/-- A choice projectable onto every role has branches projectable onto every role. -/
private theorem RecGlobalType.projectable_choice_cont' {P S L : Type} [DecidableEq L]
    {p q : P} {bs : RecGlobalType.Branches P S L} {l : L} {A : RecGlobalType P S L}
    (h : ∀ r, RecGlobalType.Projectable r (.choice p q bs)) (hl : bs.lookup l = some A)
    (r : P) : RecGlobalType.Projectable r A := by
  classical
  have hpq := RecGlobalType.ne_of_projectable_choice' (h p)
  obtain ⟨T, hT⟩ := h r
  by_cases hrp : r = p
  · subst hrp
    obtain ⟨ts, -, hlab, hc⟩ := hT.inv_select (RecGlobalType.hnf_choice' r q bs) (Ne.symm hpq)
    obtain ⟨B, hB⟩ := (RecLocalType.Branches.mem_labels_iff ts l).1
      ((hlab l).1 ((RecGlobalType.Branches.mem_labels_iff bs l).2 ⟨A, hl⟩))
    exact ⟨B, hc l A B hl hB⟩
  · by_cases hrq : r = q
    · subst hrq
      obtain ⟨ts, -, hlab, hc⟩ := hT.inv_branch (RecGlobalType.hnf_choice' p r bs) hpq
      obtain ⟨B, hB⟩ := (RecLocalType.Branches.mem_labels_iff ts l).1
        ((hlab l).1 ((RecGlobalType.Branches.mem_labels_iff bs l).2 ⟨A, hl⟩))
      exact ⟨B, hc l A B hl hB⟩
    · exact ⟨T, hT.inv_silentChoice (RecGlobalType.hnf_choice' p q bs) hrp hrq hl⟩

/-- A projectable closed guarded label-valid type has a closed guarded label-valid
projection: the computed one. -/
private theorem RecGlobalType.exists_good_projection' {P S L : Type} [DecidableEq L]
    {G : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded) (hl : G.LabelsValid) {r : P}
    (h : RecGlobalType.Projectable r G) :
    ∃ T, T.Closed ∧ T.Guarded ∧ T.LabelsValid ∧ RecGlobalType.Projects r G T := by
  classical
  obtain ⟨T0, hT0⟩ := h
  obtain ⟨T, hT, -⟩ := RecGlobalType.project?_complete hc hg hl hT0
  obtain ⟨g1, g2, g3⟩ := RecGlobalType.project?_closed_guarded_labelsValid hT
  exact ⟨T, g1, g2, g3, RecGlobalType.project?_sound hT⟩

/-- A well-formed type is projectable onto every role. -/
private theorem RecGlobalType.WellFormed.projectable' {P S L : Type} [DecidableEq P]
    [DecidableEq L] {G : RecGlobalType P S L} (h : G.WellFormed) (r : P) :
    RecGlobalType.Projectable r G := by
  classical
  obtain ⟨hc, hg, hl, hp⟩ := id h
  by_cases hr : r ∈ G.participants
  · exact hp r hr
  · exact ⟨_, RecGlobalType.project?_sound
      (RecGlobalType.project?_of_not_mem_participants hc hg hl hr)⟩

/-- Every element of the first list of an entrywise relation has a partner in the second. -/
private theorem exists_of_forall₂' {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hxy t, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨y, hy, hr⟩ := exists_of_forall₂' t x h
      exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

/-- The continuation of a send head of a good local type is good. -/
private theorem RecLocalType.good_of_hnf_send' {P S L : Type} {T T₁ : RecLocalType P S L}
    {q : P} {u : S} (hc : T.Closed) (hg : T.Guarded) (hl : T.LabelsValid)
    (h : T.hnf = .send q u T₁) : T₁.Closed ∧ T₁.Guarded ∧ T₁.LabelsValid := by
  have hc' := RecLocalType.closed_hnf hc
  have hg' := RecLocalType.guarded_hnf hc hg
  have hl' := RecLocalType.labelsValid_hnf' hl
  rw [h] at hc' hg' hl'
  cases hl' with
  | act h' => exact ⟨hc', hg', h'⟩

/-- The continuation of a receive head of a good local type is good. -/
private theorem RecLocalType.good_of_hnf_recv' {P S L : Type} {T T₁ : RecLocalType P S L}
    {p : P} {u : S} (hc : T.Closed) (hg : T.Guarded) (hl : T.LabelsValid)
    (h : T.hnf = .recv p u T₁) : T₁.Closed ∧ T₁.Guarded ∧ T₁.LabelsValid := by
  have hc' := RecLocalType.closed_hnf hc
  have hg' := RecLocalType.guarded_hnf hc hg
  have hl' := RecLocalType.labelsValid_hnf' hl
  rw [h] at hc' hg' hl'
  cases hl' with
  | act h' => exact ⟨hc', hg', h'⟩

/-- The branches of a select head of a good local type are good, with distinct labels. -/
private theorem RecLocalType.good_of_hnf_select' {P S L : Type} {T : RecLocalType P S L}
    {q : P} {ts : RecLocalType.Branches P S L} (hc : T.Closed) (hg : T.Guarded)
    (hl : T.LabelsValid) (h : T.hnf = .select q ts) :
    ts.labels.Nodup ∧ ∀ e ∈ ts.entries, e.2.Closed ∧ e.2.Guarded ∧ e.2.LabelsValid := by
  have hc' := RecLocalType.closed_hnf hc
  have hg' := RecLocalType.guarded_hnf hc hg
  have hl' := RecLocalType.labelsValid_hnf' hl
  rw [h] at hc' hg' hl'
  cases hl' with
  | choice _ hb =>
    have hbl := (RecLocalType.Branches.labelsValid_iff' ts).1 hb
    exact ⟨hbl.1, fun e he => ⟨(RecLocalType.Branches.closedAt_iff' 0 ts).1 hc' e he,
      (RecLocalType.Branches.guardedAt_iff' ts).1 hg' e he, hbl.2 e he⟩⟩

/-- The branches of a branch head of a good local type are good, with distinct labels. -/
private theorem RecLocalType.good_of_hnf_branch' {P S L : Type} {T : RecLocalType P S L}
    {p : P} {ts : RecLocalType.Branches P S L} (hc : T.Closed) (hg : T.Guarded)
    (hl : T.LabelsValid) (h : T.hnf = .branch p ts) :
    ts.labels.Nodup ∧ ∀ e ∈ ts.entries, e.2.Closed ∧ e.2.Guarded ∧ e.2.LabelsValid := by
  have hc' := RecLocalType.closed_hnf hc
  have hg' := RecLocalType.guarded_hnf hc hg
  have hl' := RecLocalType.labelsValid_hnf' hl
  rw [h] at hc' hg' hl'
  cases hl' with
  | choice _ hb =>
    have hbl := (RecLocalType.Branches.labelsValid_iff' ts).1 hb
    exact ⟨hbl.1, fun e he => ⟨(RecLocalType.Branches.closedAt_iff' 0 ts).1 hc' e he,
      (RecLocalType.Branches.guardedAt_iff' ts).1 hg' e he, hbl.2 e he⟩⟩

/-- A select over good branches with distinct labels is good. -/
private theorem RecLocalType.good_select' {P S L : Type} (q : P)
    {ts : RecLocalType.Branches P S L} (hne : ts ≠ .nil) (hnd : ts.labels.Nodup)
    (h : ∀ e ∈ ts.entries, e.2.Closed ∧ e.2.Guarded ∧ e.2.LabelsValid) :
    (RecLocalType.select q ts).Closed ∧ (RecLocalType.select q ts).Guarded ∧
      (RecLocalType.select q ts).LabelsValid :=
  ⟨(RecLocalType.Branches.closedAt_iff' 0 ts).2 fun e he => (h e he).1,
    (RecLocalType.Branches.guardedAt_iff' ts).2 fun e he => (h e he).2.1,
    .choice hne ((RecLocalType.Branches.labelsValid_iff' ts).2 ⟨hnd, fun e he => (h e he).2.2⟩)⟩

/-- A branch over good branches with distinct labels is good. -/
private theorem RecLocalType.good_branch' {P S L : Type} (p : P)
    {ts : RecLocalType.Branches P S L} (hne : ts ≠ .nil) (hnd : ts.labels.Nodup)
    (h : ∀ e ∈ ts.entries, e.2.Closed ∧ e.2.Guarded ∧ e.2.LabelsValid) :
    (RecLocalType.branch p ts).Closed ∧ (RecLocalType.branch p ts).Guarded ∧
      (RecLocalType.branch p ts).LabelsValid :=
  ⟨(RecLocalType.Branches.closedAt_iff' 0 ts).2 fun e he => (h e he).1,
    (RecLocalType.Branches.guardedAt_iff' ts).2 fun e he => (h e he).2.1,
    .choice hne ((RecLocalType.Branches.labelsValid_iff' ts).2 ⟨hnd, fun e he => (h e he).2.2⟩)⟩

/-- Projection soundness for global steps, for closed, guarded, label-valid types that are
projectable onto every role, and for every good projection before the step. -/
private theorem RecGlobalType.Step.sound' {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} {ℓ : GlobalType.Label P S L} (hs : G.Step ℓ G') :
    G.Closed → G.Guarded → G.LabelsValid → (∀ r, RecGlobalType.Projectable r G) →
      ℓ.sender ≠ ℓ.receiver ∧ ∀ (r : P) (T : RecLocalType P S L), T.Closed → T.Guarded →
        T.LabelsValid → RecGlobalType.Projects r G T → ∃ T', T'.Closed ∧ T'.Guarded ∧
          T'.LabelsValid ∧ RecGlobalType.Projects r G' T' ∧
          (r = ℓ.sender → ∃ T'', T.Step ℓ.senderAction T'' ∧ T''.TreeEq T') ∧
          (r = ℓ.receiver → ∃ T'', T.Step ℓ.receiverAction T'' ∧ T''.TreeEq T') ∧
          (r ≠ ℓ.sender → r ≠ ℓ.receiver → T.TreeEq T') := by
  classical
  refine RecGlobalType.Step.induct' (M := fun G ℓ G' => G.Closed → G.Guarded → G.LabelsValid →
    (∀ r, RecGlobalType.Projectable r G) →
      ℓ.sender ≠ ℓ.receiver ∧ ∀ (r : P) (T : RecLocalType P S L), T.Closed → T.Guarded →
        T.LabelsValid → RecGlobalType.Projects r G T → ∃ T', T'.Closed ∧ T'.Guarded ∧
          T'.LabelsValid ∧ RecGlobalType.Projects r G' T' ∧
          (r = ℓ.sender → ∃ T'', T.Step ℓ.senderAction T'' ∧ T''.TreeEq T') ∧
          (r = ℓ.receiver → ∃ T'', T.Step ℓ.receiverAction T'' ∧ T''.TreeEq T') ∧
          (r ≠ ℓ.sender → r ≠ ℓ.receiver → T.TreeEq T')) ?_ ?_ ?_ ?_ ?_ hs
  · intro p q u n _ _ _ hproj
    have hpq := RecGlobalType.ne_of_projectable_msg' (hproj p)
    refine ⟨hpq, fun r T hTc hTg hTl hT => ?_⟩
    by_cases hrp : r = p
    · subst hrp
      obtain ⟨T₁, hT₁, hP⟩ := hT.inv_send (RecGlobalType.hnf_msg' r q u n) (Ne.symm hpq)
      obtain ⟨g1, g2, g3⟩ := RecLocalType.good_of_hnf_send' hTc hTg hTl hT₁
      exact ⟨T₁, g1, g2, g3, hP, fun _ => ⟨T₁, RecLocalType.Step.of_hnf
        (by rw [hT₁]; exact .send), RecType.TreeEq.refl _⟩, fun h => absurd h hpq,
        fun h _ => absurd rfl h⟩
    · by_cases hrq : r = q
      · subst hrq
        obtain ⟨T₁, hT₁, hP⟩ := hT.inv_recv (RecGlobalType.hnf_msg' p r u n) hpq
        obtain ⟨g1, g2, g3⟩ := RecLocalType.good_of_hnf_recv' hTc hTg hTl hT₁
        exact ⟨T₁, g1, g2, g3, hP, fun h => absurd h.symm hpq, fun _ => ⟨T₁,
          RecLocalType.Step.of_hnf (by rw [hT₁]; exact .recv), RecType.TreeEq.refl _⟩,
          fun _ h => absurd rfl h⟩
      · exact ⟨T, hTc, hTg, hTl, hT.inv_silentMsg (RecGlobalType.hnf_msg' p q u n) hrp hrq,
          fun h => absurd h hrp, fun h => absurd h hrq, fun _ _ => RecType.TreeEq.refl _⟩
  · intro p q bs l n hm _ _ hl hproj
    have hpq := RecGlobalType.ne_of_projectable_choice' (hproj p)
    have hlook : bs.lookup l = some n := by
      cases hl with
      | choice _ hb =>
        rw [RecGlobalType.Branches.lookup_eq']
        exact lookup_eq_some_of_mem_of_nodup
          ((RecGlobalType.Branches.labelsValid_iff' bs).1 hb).1 hm
    refine ⟨hpq, fun r T hTc hTg hTl hT => ?_⟩
    by_cases hrp : r = p
    · subst hrp
      obtain ⟨ts, hts, hlab, hc⟩ := hT.inv_select (RecGlobalType.hnf_choice' r q bs)
        (Ne.symm hpq)
      obtain ⟨B, hB⟩ := (RecLocalType.Branches.mem_labels_iff ts l).1
        ((hlab l).1 ((RecGlobalType.Branches.mem_labels_iff bs l).2 ⟨n, hlook⟩))
      have hBm : (l, B) ∈ ts.entries := lookup_mem' l _ _
        (by rw [← RecLocalType.Branches.lookup_eq']; exact hB)
      obtain ⟨g1, g2, g3⟩ := (RecLocalType.good_of_hnf_select' hTc hTg hTl hts).2 _ hBm
      exact ⟨B, g1, g2, g3, hc l n B hlook hB, fun _ => ⟨B, RecLocalType.Step.of_hnf
        (by rw [hts]; exact .select hBm), RecType.TreeEq.refl _⟩, fun h => absurd h hpq,
        fun h _ => absurd rfl h⟩
    · by_cases hrq : r = q
      · subst hrq
        obtain ⟨ts, hts, hlab, hc⟩ := hT.inv_branch (RecGlobalType.hnf_choice' p r bs) hpq
        obtain ⟨B, hB⟩ := (RecLocalType.Branches.mem_labels_iff ts l).1
          ((hlab l).1 ((RecGlobalType.Branches.mem_labels_iff bs l).2 ⟨n, hlook⟩))
        have hBm : (l, B) ∈ ts.entries := lookup_mem' l _ _
          (by rw [← RecLocalType.Branches.lookup_eq']; exact hB)
        obtain ⟨g1, g2, g3⟩ := (RecLocalType.good_of_hnf_branch' hTc hTg hTl hts).2 _ hBm
        exact ⟨B, g1, g2, g3, hc l n B hlook hB, fun h => absurd h.symm hpq, fun _ => ⟨B,
          RecLocalType.Step.of_hnf (by rw [hts]; exact .branch hBm),
          RecType.TreeEq.refl _⟩, fun _ h => absurd rfl h⟩
      · exact ⟨T, hTc, hTg, hTl,
          hT.inv_silentChoice (RecGlobalType.hnf_choice' p q bs) hrp hrq hlook,
          fun h => absurd h hrp, fun h => absurd h hrq, fun _ _ => RecType.TreeEq.refl _⟩
  · intro p q u n n' ℓ _ ih h1 h2 h3 h4 hc hg hl hproj
    have hpq := RecGlobalType.ne_of_projectable_msg' (hproj p)
    have hln : n.LabelsValid := by
      cases hl with
      | act h => exact h
    obtain ⟨hsr, ih'⟩ := ih hc hg hln (RecGlobalType.projectable_msg_cont' hproj)
    refine ⟨hsr, fun r T hTc hTg hTl hT => ?_⟩
    by_cases hrp : r = p
    · subst hrp
      obtain ⟨T₁, hT₁, hP⟩ := hT.inv_send (RecGlobalType.hnf_msg' r q u n) (Ne.symm hpq)
      obtain ⟨g1, g2, g3⟩ := RecLocalType.good_of_hnf_send' hTc hTg hTl hT₁
      obtain ⟨T₁', g1', g2', g3', hP', -, -, hrel⟩ := ih' r T₁ g1 g2 g3 hP
      refine ⟨.send q u T₁', g1', g2', .act g3', RecGlobalType.projects_send' hP' (Ne.symm hpq),
        fun h => absurd h h1, fun h => absurd h h2, fun _ _ => ?_⟩
      refine (RecLocalType.treeEq_hnf hTc hTg).trans ?_
      rw [hT₁]
      apply RecLocalType.treeEq_of_headMatch'
      rw [RecLocalType.hnf_send', RecLocalType.hnf_send']
      exact .act (hrel h1 h2)
    · by_cases hrq : r = q
      · subst hrq
        obtain ⟨T₁, hT₁, hP⟩ := hT.inv_recv (RecGlobalType.hnf_msg' p r u n) hpq
        obtain ⟨g1, g2, g3⟩ := RecLocalType.good_of_hnf_recv' hTc hTg hTl hT₁
        obtain ⟨T₁', g1', g2', g3', hP', -, -, hrel⟩ := ih' r T₁ g1 g2 g3 hP
        refine ⟨.recv p u T₁', g1', g2', .act g3', RecGlobalType.projects_recv' hP' hpq,
          fun h => absurd h h3, fun h => absurd h h4, fun _ _ => ?_⟩
        refine (RecLocalType.treeEq_hnf hTc hTg).trans ?_
        rw [hT₁]
        apply RecLocalType.treeEq_of_headMatch'
        rw [RecLocalType.hnf_recv', RecLocalType.hnf_recv']
        exact .act (hrel h3 h4)
      · obtain ⟨T', g1, g2, g3, hP', hrel⟩ := ih' r T hTc hTg hTl
          (hT.inv_silentMsg (RecGlobalType.hnf_msg' p q u n) hrp hrq)
        exact ⟨T', g1, g2, g3, RecGlobalType.projects_silentMsg' hP' hrp hrq, hrel⟩
  · intro p q bs bs' ℓ hF hne h1 h2 h3 h4 hc hg hl hproj
    have hpq := RecGlobalType.ne_of_projectable_choice' (hproj p)
    have hb : bs.LabelsValid := by
      cases hl with
      | choice _ hb => exact hb
    have hbc := (RecGlobalType.Branches.closedAt_iff' 0 bs).1 hc
    have hbg := (RecGlobalType.Branches.guardedAt_iff' bs).1 hg
    have hbl := (RecGlobalType.Branches.labelsValid_iff' bs).1 hb
    have hlook : ∀ x ∈ bs.entries, bs.lookup x.1 = some x.2 := fun x hx => by
      rw [RecGlobalType.Branches.lookup_eq']
      exact lookup_eq_some_of_mem_of_nodup hbl.1 hx
    obtain ⟨x0, hx0⟩ : ∃ x, x ∈ bs.entries := by
      cases bs with
      | nil => exact absurd rfl hne
      | cons l0 h0 t0 => exact ⟨(l0, h0), by simp [RecType.Branches.entries]⟩
    obtain ⟨y0, hy0, -, -, hM0⟩ := exists_of_forall₂' hF x0 hx0
    have hM0' := hM0 (hbc x0 hx0) (hbg x0 hx0) (hbl.2 x0 hx0)
      (RecGlobalType.projectable_choice_cont' hproj (hlook x0 hx0))
    have hne' : bs' ≠ .nil := by
      intro h0
      rw [RecGlobalType.Branches.eq_nil_iff'] at h0
      rw [h0] at hy0
      exact absurd hy0 List.not_mem_nil
    have hlab' : bs.labels = bs'.labels := map_fst_of_forall₂' hF
    refine ⟨hM0'.1, fun r T hTc hTg hTl hT => ?_⟩
    by_cases hrp : r = p
    · subst hrp
      obtain ⟨ts, hts, hlab, hcont⟩ := hT.inv_select (RecGlobalType.hnf_choice' r q bs)
        (Ne.symm hpq)
      obtain ⟨-, hgood⟩ := RecLocalType.good_of_hnf_select' hTc hTg hTl hts
      obtain ⟨ts', hF2⟩ := RecGlobalType.Branches.exists_local'
        (fun l A' B => (B.Closed ∧ B.Guarded ∧ B.LabelsValid) ∧
          RecGlobalType.Projects r A' B ∧ ∀ C, ts.lookup l = some C → C.TreeEq B) bs' (by
          intro y hy
          obtain ⟨x, hx, hxy, -, hM⟩ := exists_of_forall₂_rev hF y hy
          have hM' := hM (hbc x hx) (hbg x hx) (hbl.2 x hx)
            (RecGlobalType.projectable_choice_cont' hproj (hlook x hx))
          obtain ⟨C, hC⟩ := (RecLocalType.Branches.mem_labels_iff ts x.1).1
            ((hlab x.1).1 ((RecGlobalType.Branches.mem_labels_iff bs x.1).2 ⟨_, hlook x hx⟩))
          have hCm : (x.1, C) ∈ ts.entries := lookup_mem' x.1 _ _
            (by rw [← RecLocalType.Branches.lookup_eq']; exact hC)
          obtain ⟨c1, c2, c3⟩ := hgood _ hCm
          obtain ⟨B, b1, b2, b3, hPB, -, -, hrel⟩ :=
            hM'.2 r C c1 c2 c3 (hcont x.1 x.2 C (hlook x hx) hC)
          refine ⟨B, ⟨b1, b2, b3⟩, hPB, fun C' hC' => ?_⟩
          rw [← hxy, hC] at hC'
          cases hC'
          exact hrel h1 h2)
      have hlab2 : bs'.labels = ts'.labels := map_fst_of_forall₂' hF2
      have hne2 : ts' ≠ .nil := by
        intro h0
        apply hne'
        rw [RecGlobalType.Branches.eq_nil_iff']
        rw [RecLocalType.Branches.eq_nil_iff'] at h0
        rw [h0] at hF2
        exact List.forall₂_nil_right_iff.1 hF2
      have hgood2 : ∀ z ∈ ts'.entries, z.2.Closed ∧ z.2.Guarded ∧ z.2.LabelsValid := by
        intro z hz
        obtain ⟨y, -, -, hQ, -⟩ := exists_of_forall₂_rev hF2 z hz
        exact hQ
      obtain ⟨s1, s2, s3⟩ := RecLocalType.good_select' q hne2
        (by rw [← hlab2, ← hlab']; exact hbl.1) hgood2
      refine ⟨.select q ts', s1, s2, s3, RecGlobalType.projects_select' (Ne.symm hpq)
        (fun l => by rw [hlab2]) (fun l A' B hA' hB => ?_), fun h => absurd h h1,
        fun h => absurd h h2, fun _ _ => ?_⟩
      · rw [RecGlobalType.Branches.lookup_eq'] at hA'
        obtain ⟨B0, hB0, -, hPB, -⟩ := labelLookup_forall₂ l hF2 A' hA'
        rw [← RecLocalType.Branches.lookup_eq', hB] at hB0
        cases hB0
        exact hPB
      · refine (RecLocalType.treeEq_hnf hTc hTg).trans ?_
        rw [hts]
        apply RecLocalType.treeEq_of_headMatch'
        rw [RecLocalType.hnf_select', RecLocalType.hnf_select']
        refine .choice (fun l => ?_) (fun l C B hC hB => ?_)
        · rw [← hlab l, hlab', hlab2]
        · rw [RecLocalType.Branches.lookup_eq'] at hB
          obtain ⟨A', -, -, -, hQ⟩ := labelLookup_forall₂_rev l hF2 B hB
          exact hQ C hC
    · by_cases hrq : r = q
      · subst hrq
        obtain ⟨ts, hts, hlab, hcont⟩ := hT.inv_branch (RecGlobalType.hnf_choice' p r bs) hpq
        obtain ⟨-, hgood⟩ := RecLocalType.good_of_hnf_branch' hTc hTg hTl hts
        obtain ⟨ts', hF2⟩ := RecGlobalType.Branches.exists_local'
          (fun l A' B => (B.Closed ∧ B.Guarded ∧ B.LabelsValid) ∧
            RecGlobalType.Projects r A' B ∧ ∀ C, ts.lookup l = some C → C.TreeEq B) bs' (by
            intro y hy
            obtain ⟨x, hx, hxy, -, hM⟩ := exists_of_forall₂_rev hF y hy
            have hM' := hM (hbc x hx) (hbg x hx) (hbl.2 x hx)
              (RecGlobalType.projectable_choice_cont' hproj (hlook x hx))
            obtain ⟨C, hC⟩ := (RecLocalType.Branches.mem_labels_iff ts x.1).1
              ((hlab x.1).1 ((RecGlobalType.Branches.mem_labels_iff bs x.1).2
                ⟨_, hlook x hx⟩))
            have hCm : (x.1, C) ∈ ts.entries := lookup_mem' x.1 _ _
              (by rw [← RecLocalType.Branches.lookup_eq']; exact hC)
            obtain ⟨c1, c2, c3⟩ := hgood _ hCm
            obtain ⟨B, b1, b2, b3, hPB, -, -, hrel⟩ :=
              hM'.2 r C c1 c2 c3 (hcont x.1 x.2 C (hlook x hx) hC)
            refine ⟨B, ⟨b1, b2, b3⟩, hPB, fun C' hC' => ?_⟩
            rw [← hxy, hC] at hC'
            cases hC'
            exact hrel h3 h4)
        have hlab2 : bs'.labels = ts'.labels := map_fst_of_forall₂' hF2
        have hne2 : ts' ≠ .nil := by
          intro h0
          apply hne'
          rw [RecGlobalType.Branches.eq_nil_iff']
          rw [RecLocalType.Branches.eq_nil_iff'] at h0
          rw [h0] at hF2
          exact List.forall₂_nil_right_iff.1 hF2
        have hgood2 : ∀ z ∈ ts'.entries, z.2.Closed ∧ z.2.Guarded ∧ z.2.LabelsValid := by
          intro z hz
          obtain ⟨y, -, -, hQ, -⟩ := exists_of_forall₂_rev hF2 z hz
          exact hQ
        obtain ⟨s1, s2, s3⟩ := RecLocalType.good_branch' p hne2
          (by rw [← hlab2, ← hlab']; exact hbl.1) hgood2
        refine ⟨.branch p ts', s1, s2, s3, RecGlobalType.projects_branch' hpq
          (fun l => by rw [hlab2]) (fun l A' B hA' hB => ?_), fun h => absurd h h3,
          fun h => absurd h h4, fun _ _ => ?_⟩
        · rw [RecGlobalType.Branches.lookup_eq'] at hA'
          obtain ⟨B0, hB0, -, hPB, -⟩ := labelLookup_forall₂ l hF2 A' hA'
          rw [← RecLocalType.Branches.lookup_eq', hB] at hB0
          cases hB0
          exact hPB
        · refine (RecLocalType.treeEq_hnf hTc hTg).trans ?_
          rw [hts]
          apply RecLocalType.treeEq_of_headMatch'
          rw [RecLocalType.hnf_branch', RecLocalType.hnf_branch']
          refine .choice (fun l => ?_) (fun l C B hC hB => ?_)
          · rw [← hlab l, hlab', hlab2]
          · rw [RecLocalType.Branches.lookup_eq'] at hB
            obtain ⟨A', -, -, -, hQ⟩ := labelLookup_forall₂_rev l hF2 B hB
            exact hQ C hC
      · have hTx : ∀ x ∈ bs.entries, RecGlobalType.Projects r x.2 T := fun x hx =>
          hT.inv_silentChoice (RecGlobalType.hnf_choice' p q bs) hrp hrq (hlook x hx)
        obtain ⟨T0, g1, g2, g3, -, hrel0⟩ := hM0'.2 r T hTc hTg hTl (hTx x0 hx0)
        refine ⟨T0, g1, g2, g3, RecGlobalType.projects_silentChoice' (fun y hy => ?_) hne' hrp
          hrq, hrel0⟩
        obtain ⟨x, hx, -, -, hM⟩ := exists_of_forall₂_rev hF y hy
        have hM' := hM (hbc x hx) (hbg x hx) (hbl.2 x hx)
          (RecGlobalType.projectable_choice_cont' hproj (hlook x hx))
        obtain ⟨Ty, -, -, -, hPy, hs1, hs2, hs3⟩ := hM'.2 r T hTc hTg hTl (hTx x hx)
        refine hPy.treeEq_right ?_
        by_cases hsnd : r = ℓ.sender
        · obtain ⟨Ty'', hsy, hty⟩ := hs1 hsnd
          obtain ⟨T0'', hs0, ht0⟩ := hrel0.1 hsnd
          exact hty.symm.trans ((RecLocalType.Step.treeEq_unique hTl hsy hs0).trans ht0)
        · by_cases hrcv : r = ℓ.receiver
          · obtain ⟨Ty'', hsy, hty⟩ := hs2 hrcv
            obtain ⟨T0'', hs0, ht0⟩ := hrel0.2.1 hrcv
            exact hty.symm.trans ((RecLocalType.Step.treeEq_unique hTl hsy hs0).trans ht0)
          · exact (hs3 hsnd hrcv).symm.trans (hrel0.2.2 hsnd hrcv)
  · intro b n ℓ _ ih hc hg hl hproj
    have hlu := RecGlobalType.labelsValid_unfold hl
    have heq := RecGlobalType.treeEq_unfold hc hg
    obtain ⟨hsr, ih'⟩ := ih (RecGlobalType.closed_unfold hc) (RecGlobalType.guarded_unfold hc hg)
      hlu (fun r => by
        obtain ⟨T, hT⟩ := hproj r
        exact ⟨T, hT.of_treeEq hlu heq⟩)
    exact ⟨hsr, fun r T hTc hTg hTl hT => ih' r T hTc hTg hTl (hT.of_treeEq hlu heq)⟩

/-- Global steps preserve well-formedness. -/
theorem RecGlobalType.WellFormed.step {P S L : Type} [DecidableEq P] [DecidableEq L]
    {G G' : RecGlobalType P S L} {ℓ : GlobalType.Label P S L} (hG : G.WellFormed)
    (hs : G.Step ℓ G') : G'.WellFormed := by
  obtain ⟨hc, hg, hl, -⟩ := id hG
  obtain ⟨hc', hg', hl'⟩ := RecGlobalType.Step.good' hs hc hg hl
  refine ⟨hc', hg', hl', fun r _ => ?_⟩
  obtain ⟨T, g1, g2, g3, hT⟩ :=
    RecGlobalType.exists_good_projection' hc hg hl (hG.projectable' r)
  obtain ⟨T', -, -, -, hT', -⟩ :=
    (RecGlobalType.Step.sound' hs hc hg hl hG.projectable').2 r T g1 g2 g3 hT
  exact ⟨T', hT'⟩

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
  obtain ⟨hc, hg, hl, -⟩ := id hG
  obtain ⟨hsr, hsound⟩ := RecGlobalType.Step.sound' hs hc hg hl hG.projectable'
  refine ⟨hsr, fun r => ?_⟩
  obtain ⟨T, g1, g2, g3, hT⟩ :=
    RecGlobalType.exists_good_projection' hc hg hl (hG.projectable' r)
  obtain ⟨T', -, -, -, hT', h1, h2, h3⟩ := hsound r T g1 g2 g3 hT
  exact ⟨T, T', hT, hT', h1, h2, h3⟩

/-! ## Agreement with finite steps -/

/-- The entries of an embedded branch list are the embedded entries. -/
private theorem GlobalType.Branches.entries_toRec' {P S L : Type} :
    ∀ (bs : GlobalType.Branches P S L),
      bs.toRec.entries = bs.entries.map fun e => (e.1, e.2.toRec)
  | .nil => rfl
  | .cons l h t => by
    simp only [GlobalType.Branches.toRec, RecType.Branches.entries,
      GlobalType.Branches.entries, List.map_cons, GlobalType.Branches.entries_toRec' t]

mutual
/-- The embedding of finite global types is injective. -/
private theorem GlobalType.toRec_injective' {P S L : Type} :
    ∀ {G H : GlobalType P S L}, G.toRec = H.toRec → G = H
  | .end, .end, _ => rfl
  | .end, .msg _ _ _ _, h => by simp [GlobalType.toRec] at h
  | .end, .choice _ _ _, h => by simp [GlobalType.toRec] at h
  | .msg _ _ _ _, .end, h => by simp [GlobalType.toRec] at h
  | .msg _ _ _ _, .msg _ _ _ _, h => by
    simp only [GlobalType.toRec, RecType.act.injEq, Prod.mk.injEq, and_assoc] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    rw [GlobalType.toRec_injective' h]
  | .msg _ _ _ _, .choice _ _ _, h => by simp [GlobalType.toRec] at h
  | .choice _ _ _, .end, h => by simp [GlobalType.toRec] at h
  | .choice _ _ _, .msg _ _ _ _, h => by simp [GlobalType.toRec] at h
  | .choice _ _ _, .choice _ _ _, h => by
    simp only [GlobalType.toRec, RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [GlobalType.Branches.toRec_injective' h]

/-- The embedding of finite branch lists is injective. -/
private theorem GlobalType.Branches.toRec_injective' {P S L : Type} :
    ∀ {bs bs' : GlobalType.Branches P S L}, bs.toRec = bs'.toRec → bs = bs'
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _ _, h => by simp [GlobalType.Branches.toRec] at h
  | .cons _ _ _, .nil, h => by simp [GlobalType.Branches.toRec] at h
  | .cons _ _ _, .cons _ _ _, e => by
    simp only [GlobalType.Branches.toRec, RecType.Branches.cons.injEq] at e
    obtain ⟨rfl, e1, e2⟩ := e
    rw [GlobalType.toRec_injective' e1, GlobalType.Branches.toRec_injective' e2]
end

/-- The embedding maps finite steps to recursive steps. -/
private theorem GlobalType.Step.toRec' {P S L : Type} {G G' : GlobalType P S L}
    {ℓ : GlobalType.Label P S L} (h : G.Step ℓ G') : G.toRec.Step ℓ G'.toRec := by
  refine GlobalType.Step.rec (motive_1 := fun G ℓ G' _ => G.toRec.Step ℓ G'.toRec)
    (motive_2 := fun bs ℓ bs' _ => RecGlobalType.Branches.Step bs.toRec ℓ bs'.toRec)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros
    exact .msg
  · intro _ _ bs l n hm
    exact .choice (by
      rw [GlobalType.Branches.entries_toRec']
      exact List.mem_map.2 ⟨(l, n), hm, rfl⟩)
  · intro _ _ _ _ _ _ _ h1 h2 h3 h4 ih
    exact .msgCongr ih h1 h2 h3 h4
  · intro _ _ bs _ _ _ hne h1 h2 h3 h4 ih
    refine .choiceCongr ih ?_ h1 h2 h3 h4
    cases bs with
    | nil => exact absurd rfl hne
    | cons _ _ _ => simp [GlobalType.Branches.toRec]
  · intro _
    exact .nil
  · intro _ _ _ _ _ _ _ _ ih1 ih2
    exact .cons ih1 ih2

/-- Branch steps of an embedded finite branch list come from finite branch steps. -/
private theorem GlobalType.Branches.lift' {P S L : Type} {ℓ : GlobalType.Label P S L} :
    ∀ (bs0 : GlobalType.Branches P S L) (bs' : RecGlobalType.Branches P S L),
      List.Forall₂ (fun x y => x.1 = y.1 ∧ (RecGlobalType.Step x.2) ℓ y.2 ∧
        ∀ G : GlobalType P S L, G.toRec = x.2 → ∃ G', G'.toRec = y.2 ∧ G.Step ℓ G')
        bs0.toRec.entries bs'.entries →
      ∃ bs0' : GlobalType.Branches P S L, bs0'.toRec = bs' ∧
        GlobalType.Branches.Step bs0 ℓ bs0'
  | .nil, .nil, _ => ⟨.nil, rfl, .nil⟩
  | .nil, .cons _ _ _, h => by
    simp [GlobalType.Branches.toRec, RecType.Branches.entries] at h
  | .cons _ _ _, .nil, h => by
    simp [GlobalType.Branches.toRec, RecType.Branches.entries] at h
  | .cons l h t, .cons _ _ t', hf => by
    simp only [GlobalType.Branches.toRec, RecType.Branches.entries,
      List.forall₂_cons] at hf
    obtain ⟨⟨hl, -, hM⟩, ht⟩ := hf
    subst hl
    obtain ⟨h0, rfl, hs⟩ := hM h rfl
    obtain ⟨t0, rfl, hts⟩ := GlobalType.Branches.lift' t t' ht
    exact ⟨.cons l h0 t0, rfl, .cons hs hts⟩

/-- Every step of an embedded finite type is the embedding of a finite step. -/
private theorem GlobalType.Step.ofRec' {P S L : Type} {X X' : RecGlobalType P S L}
    {ℓ : GlobalType.Label P S L} (h : X.Step ℓ X') :
    ∀ G : GlobalType P S L, G.toRec = X → ∃ G', G'.toRec = X' ∧ G.Step ℓ G' := by
  refine RecGlobalType.Step.induct' (M := fun X ℓ X' => ∀ G : GlobalType P S L,
    G.toRec = X → ∃ G', G'.toRec = X' ∧ G.Step ℓ G') ?_ ?_ ?_ ?_ ?_ h
  · intro p q u n G hG
    cases G with
    | msg _ _ _ n' =>
      simp only [GlobalType.toRec, RecType.act.injEq, Prod.mk.injEq, and_assoc] at hG
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hG
      exact ⟨n', rfl, .msg⟩
    | «end» => simp [GlobalType.toRec] at hG
    | choice _ _ _ => simp [GlobalType.toRec] at hG
  · intro p q bs l n hm G hG
    cases G with
    | choice _ _ bs0 =>
      simp only [GlobalType.toRec, RecType.choice.injEq, Prod.mk.injEq, and_assoc] at hG
      obtain ⟨rfl, rfl, rfl⟩ := hG
      rw [GlobalType.Branches.entries_toRec'] at hm
      obtain ⟨⟨l', n0⟩, hm0, he⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨n0, rfl, .choice hm0⟩
    | «end» => simp [GlobalType.toRec] at hG
    | msg _ _ _ _ => simp [GlobalType.toRec] at hG
  · intro p q u n n' ℓ _ ih h1 h2 h3 h4 G hG
    cases G with
    | msg _ _ _ n0 =>
      simp only [GlobalType.toRec, RecType.act.injEq, Prod.mk.injEq, and_assoc] at hG
      obtain ⟨rfl, rfl, rfl, hn⟩ := hG
      obtain ⟨n0', hn', hs⟩ := ih n0 hn
      exact ⟨.msg _ _ _ n0', by rw [GlobalType.toRec, hn'], .msgCongr hs h1 h2 h3 h4⟩
    | «end» => simp [GlobalType.toRec] at hG
    | choice _ _ _ => simp [GlobalType.toRec] at hG
  · intro p q bs bs' ℓ hF hne h1 h2 h3 h4 G hG
    cases G with
    | choice _ _ bs0 =>
      simp only [GlobalType.toRec, RecType.choice.injEq, Prod.mk.injEq, and_assoc] at hG
      obtain ⟨rfl, rfl, rfl⟩ := hG
      obtain ⟨bs0', hb', hs⟩ := GlobalType.Branches.lift' bs0 bs' hF
      refine ⟨.choice _ _ bs0', by rw [GlobalType.toRec, hb'], .choiceCongr hs ?_ h1 h2 h3 h4⟩
      rintro rfl
      exact hne rfl
    | «end» => simp [GlobalType.toRec] at hG
    | msg _ _ _ _ => simp [GlobalType.toRec] at hG
  · intro b n ℓ _ _ G hG
    cases G <;> simp [GlobalType.toRec] at hG

/-- F5: the embedding of finite global types preserves and reflects steps. -/
theorem GlobalType.step_toRec_iff {P S L : Type} {G G' : GlobalType P S L}
    {ℓ : GlobalType.Label P S L} : G.Step ℓ G' ↔ G.toRec.Step ℓ G'.toRec := by
  refine ⟨GlobalType.Step.toRec', fun h => ?_⟩
  obtain ⟨G'', hG'', hs⟩ := GlobalType.Step.ofRec' h G rfl
  rw [GlobalType.toRec_injective' hG''] at hs
  exact hs

/-- F5: every step of an embedded finite global type lands in the image of the embedding. -/
theorem GlobalType.step_toRec_image {P S L : Type} {G : GlobalType P S L}
    {ℓ : GlobalType.Label P S L} {X : RecGlobalType P S L} (h : G.toRec.Step ℓ X) :
    ∃ G' : GlobalType P S L, G'.toRec = X := by
  obtain ⟨G', hG', -⟩ := GlobalType.Step.ofRec' h G rfl
  exact ⟨G', hG'⟩

end Cslib.SessionTypes
