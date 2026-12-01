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

/-- A continuation found by `lookup` is closed under the binders of its branch list. -/
private theorem RecGlobalType.Branches.closedAt_of_lookup {P S L : Type} [DecidableEq L] :
    ∀ (bs : RecGlobalType.Branches P S L) (k : Nat) (l : L) (v : RecGlobalType P S L),
      bs.closedAt k = true → bs.lookup l = some v → v.closedAt k = true
  | .nil, _, _, _, _, h => by simp [RecType.Branches.lookup] at h
  | .cons label head tail, k, l, v, hc, h => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc
    by_cases hl : l = label
    · simp only [RecType.Branches.lookup, hl, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hc.1
    · simp only [RecType.Branches.lookup, hl, ↓reduceIte] at h
      exact RecGlobalType.Branches.closedAt_of_lookup tail k l v hc.2 h

/-- A continuation found by `lookup` in a guarded branch list is guarded. -/
private theorem RecGlobalType.Branches.guardedAt_of_lookup {P S L : Type} [DecidableEq L] :
    ∀ (bs : RecGlobalType.Branches P S L) (l : L) (v : RecGlobalType P S L),
      bs.guardedAt = true → bs.lookup l = some v → v.guardedAt 0 = true
  | .nil, _, _, _, h => by simp [RecType.Branches.lookup] at h
  | .cons label head tail, l, v, hg, h => by
    simp only [RecType.Branches.guardedAt, Bool.and_eq_true] at hg
    by_cases hl : l = label
    · simp only [RecType.Branches.lookup, hl, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hg.1
    · simp only [RecType.Branches.lookup, hl, ↓reduceIte] at h
      exact RecGlobalType.Branches.guardedAt_of_lookup tail l v hg.2 h

/-- A continuation found by `lookup` in a label-valid branch list is label-valid. -/
private theorem RecGlobalType.Branches.labelsValid_of_lookup {P S L : Type} [DecidableEq L] :
    ∀ (bs : RecGlobalType.Branches P S L) (l : L) (v : RecGlobalType P S L),
      bs.LabelsValid → bs.lookup l = some v → v.LabelsValid
  | .nil, _, _, _, h => by simp [RecType.Branches.lookup] at h
  | .cons label head tail, l, v, hv, h => by
    cases hv with
    | cons _ hh ht =>
      by_cases hl : l = label
      · simp only [RecType.Branches.lookup, hl, ↓reduceIte, Option.some.injEq] at h
        exact h ▸ hh
      · simp only [RecType.Branches.lookup, hl, ↓reduceIte] at h
        exact RecGlobalType.Branches.labelsValid_of_lookup tail l v ht h

/-- A continuation found by `lookup` is an entry. -/
private theorem RecGlobalType.Branches.mem_entries_of_lookup {P S L : Type} [DecidableEq L] :
    ∀ (bs : RecGlobalType.Branches P S L) (l : L) (v : RecGlobalType P S L),
      bs.lookup l = some v → (l, v) ∈ bs.entries
  | .nil, _, _, h => by simp [RecType.Branches.lookup] at h
  | .cons label head tail, l, v, h => by
    by_cases hl : l = label
    · simp only [RecType.Branches.lookup, hl, ↓reduceIte, Option.some.injEq] at h
      subst h hl
      simp [RecType.Branches.entries]
    · simp only [RecType.Branches.lookup, hl, ↓reduceIte] at h
      have := RecGlobalType.Branches.mem_entries_of_lookup tail l v h
      simp [RecType.Branches.entries, this]

/-- In a label-valid branch list every entry is found by `lookup`. -/
private theorem RecGlobalType.Branches.lookup_of_mem_entries {P S L : Type} [DecidableEq L] :
    ∀ (bs : RecGlobalType.Branches P S L) (l : L) (v : RecGlobalType P S L),
      bs.LabelsValid → (l, v) ∈ bs.entries → bs.lookup l = some v
  | .nil, _, _, _, h => by simp [RecType.Branches.entries] at h
  | .cons label head tail, l, v, hv, h => by
    cases hv with
    | cons hnot _ ht =>
      simp only [RecType.Branches.entries, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · simp [RecType.Branches.lookup]
      · have hl : l ≠ label := by
          rintro rfl
          exact hnot (by
            simp only [RecType.Branches.labels, List.mem_map]
            exact ⟨(l, v), h, rfl⟩)
        simp only [RecType.Branches.lookup, hl, ↓reduceIte]
        exact RecGlobalType.Branches.lookup_of_mem_entries tail l v ht h

/-- A nonempty branch list finds its first label. -/
private theorem RecGlobalType.Branches.exists_lookup_of_ne_nil {P S L : Type} [DecidableEq L]
    {bs : RecGlobalType.Branches P S L} (h : bs ≠ .nil) : ∃ l v, bs.lookup l = some v := by
  cases bs with
  | nil => exact absurd rfl h
  | cons label head _ => exact ⟨label, head, by simp [RecType.Branches.lookup]⟩

/-- The head normal form of a label-valid type is label-valid. -/
private theorem RecGlobalType.labelsValid_hnf {P S L : Type} {G : RecGlobalType P S L}
    (hl : G.LabelsValid) : G.hnf.LabelsValid := by
  unfold RecType.hnf
  generalize G.leadingMus = n
  induction n generalizing G with
  | zero => exact hl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (RecGlobalType.labelsValid_unfold hl)

/-- The head normal form of a closed guarded type is a completion, a message or a choice. -/
private theorem RecGlobalType.hnf_cases' {P S L : Type} {G : RecGlobalType P S L}
    (hc : G.Closed) (hg : G.Guarded) :
    G.hnf = .end ∨ (∃ p q u next, G.hnf = .msg p q u next) ∨
      ∃ p q bs, G.hnf = RecGlobalType.choice p q bs := by
  have h1 := RecGlobalType.hnf_ne_mu hc hg
  have h2 := RecGlobalType.hnf_ne_var hc hg
  generalize G.hnf = x at h1 h2 ⊢
  cases x with
  | «end» => exact Or.inl rfl
  | act hd' n => obtain ⟨p, q, u⟩ := hd'; exact Or.inr (Or.inl ⟨p, q, u, n, rfl⟩)
  | choice hd' b => obtain ⟨p, q⟩ := hd'; exact Or.inr (Or.inr ⟨p, q, b, rfl⟩)
  | mu body => exact absurd rfl (h1 body)
  | var i => exact absurd rfl (h2 i)

/-- A closed guarded type. -/
private def RecGlobalType.Good {P S L : Type} (G : RecGlobalType P S L) : Prop :=
  G.Closed ∧ G.Guarded

/-- An observation edge keeps a type closed and guarded. -/
private theorem RecGlobalType.Good.obsEdge {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} {obs : RecGlobalType.Obs P S L} (h : G.Good)
    (he : RecType.ObsEdge G obs G') : G'.Good := by
  obtain ⟨hc, hg⟩ := h
  have hc' := RecGlobalType.closed_hnf hc
  have hg' := RecGlobalType.guarded_hnf hc hg
  cases he with
  | done _ => exact ⟨hc, hg⟩
  | choiceHead _ => exact ⟨hc, hg⟩
  | act h1 =>
    rw [h1] at hc' hg'
    exact ⟨hc', hg'⟩
  | choice h1 h2 =>
    rw [h1] at hc' hg'
    exact ⟨RecGlobalType.Branches.closedAt_of_lookup _ 0 _ _ hc' h2,
      RecGlobalType.Branches.guardedAt_of_lookup _ _ _ hg' h2⟩

/-- Reachable types of a closed guarded type are closed and guarded. -/
private theorem RecGlobalType.Good.canReach {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} (h : G.Good) (hr : RecGlobalType.obsLTS.CanReach G G') :
    G'.Good := by
  obtain ⟨μs, hm⟩ := hr
  induction hm with
  | refl => exact h
  | stepL htr _ ih => exact ih (RecGlobalType.Good.obsEdge h htr)

/-- An observation edge keeps a type label-valid. -/
private theorem RecGlobalType.labelsValid_obsEdge {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} {obs : RecGlobalType.Obs P S L} (h : G.LabelsValid)
    (he : RecType.ObsEdge G obs G') : G'.LabelsValid := by
  have hl' := RecGlobalType.labelsValid_hnf h
  cases he with
  | done _ => exact h
  | choiceHead _ => exact h
  | act h1 =>
    rw [h1] at hl'
    cases hl' with
    | act h => exact h
  | choice h1 h2 =>
    rw [h1] at hl'
    cases hl' with
    | choice _ h => exact RecGlobalType.Branches.labelsValid_of_lookup _ _ _ h h2

/-- Reachable types of a label-valid type are label-valid. -/
private theorem RecGlobalType.labelsValid_canReach {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} (h : G.LabelsValid)
    (hr : RecGlobalType.obsLTS.CanReach G G') : G'.LabelsValid := by
  obtain ⟨μs, hm⟩ := hr
  induction hm with
  | refl => exact h
  | stepL htr _ ih => exact ih (RecGlobalType.labelsValid_obsEdge h htr)

/-- `G'` is a continuation of `G`: after its message, or under one label of its choice. -/
private def RecGlobalType.Succ {P S L : Type} [DecidableEq L] (G G' : RecGlobalType P S L) :
    Prop :=
  (∃ p q u, G.hnf = .msg p q u G') ∨
    ∃ p q bs l, G.hnf = RecGlobalType.choice p q bs ∧ bs.lookup l = some G'

/-- An observation edge is a self-loop or a continuation step. -/
private theorem RecGlobalType.obsEdge_cases {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} {obs : RecGlobalType.Obs P S L}
    (h : RecType.ObsEdge G obs G') : G' = G ∨ RecGlobalType.Succ G G' := by
  cases h with
  | done _ => exact Or.inl rfl
  | choiceHead _ => exact Or.inl rfl
  | act h1 => exact Or.inr (Or.inl ⟨_, _, _, h1⟩)
  | choice h1 h2 => exact Or.inr (Or.inr ⟨_, _, _, _, h1, h2⟩)

/-- A continuation step is an observation edge. -/
private theorem RecGlobalType.Succ.obsEdge {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} (h : RecGlobalType.Succ G G') :
    ∃ obs, RecType.ObsEdge G obs G' := by
  rcases h with ⟨p, q, u, h⟩ | ⟨p, q, bs, l, h1, h2⟩
  · exact ⟨_, .act h⟩
  · exact ⟨_, .choice h1 h2⟩

/-- Reachability in the observation system extends by a continuation step. -/
private theorem RecGlobalType.canReach_succ {P S L : Type} [DecidableEq L]
    {G G' G'' : RecGlobalType P S L} (h : RecGlobalType.obsLTS.CanReach G G')
    (h' : RecGlobalType.Succ G' G'') : RecGlobalType.obsLTS.CanReach G G'' := by
  obtain ⟨μs, hm⟩ := h
  obtain ⟨obs, he⟩ := h'.obsEdge
  exact ⟨μs ++ [obs], _root_.Cslib.LTS.MTr.comp _ hm (_root_.Cslib.LTS.MTr.single _ he)⟩

/-- Induction along reachability by continuation steps. -/
private theorem RecGlobalType.canReach_induction {P S L : Type} [DecidableEq L]
    {G : RecGlobalType P S L} (motive : RecGlobalType P S L → Prop) (base : motive G)
    (step : ∀ A B, RecGlobalType.obsLTS.CanReach G A → motive A → RecGlobalType.Succ A B →
      motive B)
    {G' : RecGlobalType P S L} (h : RecGlobalType.obsLTS.CanReach G G') : motive G' := by
  obtain ⟨μs, hm⟩ := h
  induction μs using List.reverseRecOn generalizing G' with
  | nil =>
    rw [_root_.Cslib.LTS.MTr.nil_iff] at hm
    exact hm ▸ base
  | append_singleton μs μ ih =>
    obtain ⟨A, hA, hB⟩ := (_root_.Cslib.LTS.MTr.append_iff _).1 hm
    have hA' := ih hA
    have hB' := (_root_.Cslib.LTS.MTr.singleton_iff _ _ _ _).1 hB
    rcases RecGlobalType.obsEdge_cases hB' with rfl | hs
    · exact hA'
    · exact step A G' ⟨μs, hA⟩ hA' hs

/-- Inversion of global observation edges. -/
private theorem RecGlobalType.obsEdge_msg_inv {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} {p q : P} {u : S}
    (h : RecType.ObsEdge G (.msg p q u) G') : G.hnf = .msg p q u G' := by
  cases h with
  | act h => exact h

/-- Inversion of global observation edges. -/
private theorem RecGlobalType.obsEdge_choiceHead_inv {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} {p q : P} (h : RecType.ObsEdge G (RecGlobalType.Obs.choiceHead p
        q) G') :
    ∃ bs, G.hnf = RecGlobalType.choice p q bs := by
  cases h with
  | choiceHead h => exact ⟨_, h⟩

/-- Inversion of global observation edges. -/
private theorem RecGlobalType.obsEdge_choice_inv {P S L : Type} [DecidableEq L]
    {G G' : RecGlobalType P S L} {p q : P} {l : L}
    (h : RecType.ObsEdge G (RecGlobalType.Obs.choice p q l) G') :
    ∃ bs, G.hnf = RecGlobalType.choice p q bs ∧ bs.lookup l = some G' := by
  cases h with
  | choice h1 h2 => exact ⟨_, h1, h2⟩

/-- Reachability is matched across regular-tree equality. -/
private theorem RecGlobalType.canReach_of_treeEq {P S L : Type} [DecidableEq L]
    {A A' X : RecGlobalType P S L} (h : A.TreeEq A') (hr : RecGlobalType.obsLTS.CanReach A X) :
    ∃ X', RecGlobalType.obsLTS.CanReach A' X' ∧ X.TreeEq X' := by
  refine RecGlobalType.canReach_induction
    (fun B => ∃ X', RecGlobalType.obsLTS.CanReach A' X' ∧ B.TreeEq X')
    ⟨A', _root_.Cslib.LTS.CanReach.refl _ A', h⟩ (fun B C _ ⟨B', hB', hs⟩ hBC => ?_) hr
  obtain ⟨obs, he⟩ := hBC.obsEdge
  obtain ⟨C', he', hs'⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hs he
  rcases RecGlobalType.obsEdge_cases he' with rfl | hsucc
  · exact ⟨_, hB', hs'⟩
  · exact ⟨C', RecGlobalType.canReach_succ hB' hsucc, hs'⟩

/-- Reachability extends backwards by an observation edge. -/
private theorem RecGlobalType.canReach_cons {P S L : Type} [DecidableEq L]
    {G G' X : RecGlobalType P S L} {obs : RecGlobalType.Obs P S L}
    (he : RecType.ObsEdge G obs G') (h : RecGlobalType.obsLTS.CanReach G' X) :
    RecGlobalType.obsLTS.CanReach G X := by
  obtain ⟨μs, hm⟩ := h
  exact ⟨obs :: μs, .stepL he hm⟩

/-- The head of `G` is a message or choice with `r` as sender or receiver (the body of
`Involved`, available before it). -/
private def RecGlobalType.HeadInv {P S L : Type} (r : P) (G : RecGlobalType P S L) : Prop :=
  (∃ q u next, G.hnf = .msg r q u next) ∨ (∃ p u next, G.hnf = .msg p r u next) ∨
    (∃ q branches, G.hnf = RecGlobalType.choice r q branches) ∨
    ∃ p branches, G.hnf = RecGlobalType.choice p r branches

/-- Head involvement is invariant under regular-tree equality. -/
private theorem RecGlobalType.headInv_of_treeEq {P S L : Type} [DecidableEq L] {r : P}
    {A A' : RecGlobalType P S L} (h : A.TreeEq A') (hi : A.HeadInv r) : A'.HeadInv r := by
  rcases hi with ⟨q, u, n, hA⟩ | ⟨p, u, n, hA⟩ | ⟨q, bs, hA⟩ | ⟨p, bs, hA⟩
  · obtain ⟨_, hy, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
      (RecType.ObsEdge.act (G := A) hA)
    exact Or.inl ⟨_, _, _, RecGlobalType.obsEdge_msg_inv hy⟩
  · obtain ⟨_, hy, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
      (RecType.ObsEdge.act (G := A) hA)
    exact Or.inr (Or.inl ⟨_, _, _, RecGlobalType.obsEdge_msg_inv hy⟩)
  · obtain ⟨_, hy, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
      (RecType.ObsEdge.choiceHead (G := A) hA)
    obtain ⟨_, hA'⟩ := RecGlobalType.obsEdge_choiceHead_inv hy
    exact Or.inr (Or.inr (Or.inl ⟨_, _, hA'⟩))
  · obtain ⟨_, hy, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
      (RecType.ObsEdge.choiceHead (G := A) hA)
    obtain ⟨_, hA'⟩ := RecGlobalType.obsEdge_choiceHead_inv hy
    exact Or.inr (Or.inr (Or.inr ⟨_, _, hA'⟩))

mutual
/-- Shifting does not change participants. -/
private theorem RecGlobalType.participants_liftAt {P S L : Type} [DecidableEq P] :
    ∀ (G : RecGlobalType P S L) (k : Nat), (RecGlobalType.participants (G.liftAt k)) =
        G.participants
  | .end, _ => rfl
  | .msg _ _ _ n, k => by
    simp only [RecType.liftAt, RecGlobalType.participants,
      RecGlobalType.participants_liftAt n k]
  | .choice _ _ bs, k => by
    simp only [RecType.liftAt, RecGlobalType.participants,
      RecGlobalType.Branches.participants_liftAt bs k]
  | .mu b, k => by
    simp only [RecType.liftAt, RecGlobalType.participants,
      RecGlobalType.participants_liftAt b (k + 1)]
  | .var i, k => by
    simp only [RecType.liftAt]
    split <;> rfl

/-- Shifting does not change the participants of a branch list. -/
private theorem RecGlobalType.Branches.participants_liftAt {P S L : Type} [DecidableEq P] :
    ∀ (bs : RecGlobalType.Branches P S L) (k : Nat),
      (RecGlobalType.Branches.participants (bs.liftAt k)) = bs.participants
  | .nil, _ => rfl
  | .cons _ h t, k => by
    simp only [RecType.Branches.liftAt, RecGlobalType.Branches.participants,
      RecGlobalType.participants_liftAt h k, RecGlobalType.Branches.participants_liftAt t k]
end

mutual
/-- Substitution adds at most the participants of the substituted type. -/
private theorem RecGlobalType.participants_substAt {P S L : Type} [DecidableEq P] :
    ∀ (G : RecGlobalType P S L) (k : Nat) (v : RecGlobalType P S L),
      (RecGlobalType.participants (G.substAt k v)) ⊆ G.participants ∪ v.participants
  | .end, _, _ => by simp [RecType.substAt, RecGlobalType.participants]
  | .msg p q _ n, k, v => by
    have ih := RecGlobalType.participants_substAt n k v
    simp only [RecType.substAt, RecGlobalType.participants]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
    rcases hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · rcases Finset.mem_union.1 (ih h) with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
  | .choice p q bs, k, v => by
    have ih := RecGlobalType.Branches.participants_substAt bs k v
    simp only [RecType.substAt, RecGlobalType.participants]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
    rcases hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · rcases Finset.mem_union.1 (ih h) with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
  | .mu b, k, v => by
    have ih := RecGlobalType.participants_substAt b (k + 1) (v.liftAt 0)
    rw [RecGlobalType.participants_liftAt] at ih
    simpa only [RecType.substAt, RecGlobalType.participants] using ih
  | .var i, k, v => by
    simp only [RecType.substAt]
    split
    · simp [RecGlobalType.participants]
    · split
      · exact Finset.subset_union_right
      · simp [RecGlobalType.participants]

/-- Substitution in a branch list adds at most the participants of the substituted type. -/
private theorem RecGlobalType.Branches.participants_substAt {P S L : Type} [DecidableEq P] :
    ∀ (bs : RecGlobalType.Branches P S L) (k : Nat) (v : RecGlobalType P S L),
      (RecGlobalType.Branches.participants (bs.substAt k v)) ⊆ bs.participants ∪ v.participants
  | .nil, _, _ => by simp [RecType.Branches.substAt, RecGlobalType.Branches.participants]
  | .cons _ h t, k, v => by
    have ih1 := RecGlobalType.participants_substAt h k v
    have ih2 := RecGlobalType.Branches.participants_substAt t k v
    simp only [RecType.Branches.substAt, RecGlobalType.Branches.participants]
    intro x hx
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · rcases Finset.mem_union.1 (ih1 hx) with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases Finset.mem_union.1 (ih2 hx) with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
end

/-- The head normal form has no more participants. -/
private theorem RecGlobalType.participants_hnf {P S L : Type} [DecidableEq P]
    (G : RecGlobalType P S L) : (RecGlobalType.participants G.hnf) ⊆ G.participants := by
  unfold RecType.hnf
  generalize G.leadingMus = n
  induction n generalizing G with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine (ih _).trans ?_
    cases G with
    | mu b =>
      intro x hx
      have := RecGlobalType.participants_substAt b 0 (.mu b) hx
      simpa [RecGlobalType.participants] using this
    | _ => exact Finset.Subset.refl _

/-- A continuation found by `lookup` has no more participants than its branch list. -/
private theorem RecGlobalType.Branches.participants_of_lookup {P S L : Type} [DecidableEq P]
    [DecidableEq L] :
    ∀ (bs : RecGlobalType.Branches P S L) (l : L) (v : RecGlobalType P S L),
      bs.lookup l = some v → v.participants ⊆ bs.participants
  | .nil, _, _, h => by simp [RecType.Branches.lookup] at h
  | .cons label h t, l, v, hv => by
    simp only [RecGlobalType.Branches.participants]
    by_cases hl : l = label
    · simp only [RecType.Branches.lookup, hl, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      exact Finset.subset_union_left
    · simp only [RecType.Branches.lookup, hl, ↓reduceIte] at hv
      exact (RecGlobalType.Branches.participants_of_lookup t l v hv).trans
        Finset.subset_union_right

/-- Reachable types have no more participants. -/
private theorem RecGlobalType.participants_canReach {P S L : Type} [DecidableEq P]
    [DecidableEq L] {G G' : RecGlobalType P S L} (h : RecGlobalType.obsLTS.CanReach G G') :
    G'.participants ⊆ G.participants := by
  refine RecGlobalType.canReach_induction (fun A => A.participants ⊆ G.participants)
    (Finset.Subset.refl _) (fun A B _ hA hAB => ?_) h
  refine Finset.Subset.trans ?_ ((RecGlobalType.participants_hnf A).trans hA)
  rcases hAB with ⟨p, q, u, hs⟩ | ⟨p, q, bs, l, hs, hv⟩ <;> rw [hs] <;>
    intro x hx <;> simp only [RecGlobalType.participants, Finset.mem_insert]
  · exact Or.inr (Or.inr hx)
  · exact Or.inr (Or.inr (RecGlobalType.Branches.participants_of_lookup bs l B hv hx))

/-- A role involved at the head is a participant. -/
private theorem RecGlobalType.mem_participants_of_headInv {P S L : Type} [DecidableEq P]
    {r : P} {G : RecGlobalType P S L} (h : G.HeadInv r) : r ∈ G.participants := by
  apply RecGlobalType.participants_hnf
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;>
    simp [RecGlobalType.participants]

/-- A syntactic occurrence of a role in a message or choice, at a depth through messages,
choices and binders. -/
private inductive RecGlobalType.Occ {P S L : Type} (r : P) : RecGlobalType P S L → Nat → Prop
  | msgHere {p q : P} {u : S} {n : RecGlobalType P S L} : (r = p ∨ r = q) →
    RecGlobalType.Occ r (.msg p q u n) 0
  | choiceHere {p q : P} {bs : RecGlobalType.Branches P S L} : (r = p ∨ r = q) →
    RecGlobalType.Occ r (.choice p q bs) 0
  | msgNext {p q : P} {u : S} {n : RecGlobalType P S L} {d : Nat} :
    RecGlobalType.Occ r n d → RecGlobalType.Occ r (.msg p q u n) (d + 1)
  | choiceNext {p q : P} {bs : RecGlobalType.Branches P S L} {l : L}
    {v : RecGlobalType P S L} {d : Nat} : (l, v) ∈ bs.entries → RecGlobalType.Occ r v d →
    RecGlobalType.Occ r (.choice p q bs) (d + 1)
  | mu {b : RecGlobalType P S L} {d : Nat} : RecGlobalType.Occ r b d →
    RecGlobalType.Occ r (.mu b) (d + 1)

mutual
/-- Every participant occurs syntactically at some depth. -/
private theorem RecGlobalType.occ_of_mem {P S L : Type} [DecidableEq P] {r : P} :
    ∀ (G : RecGlobalType P S L), r ∈ G.participants → ∃ d, RecGlobalType.Occ r G d
  | .end, h => by simp [RecGlobalType.participants] at h
  | .msg p q _ n, h => by
    simp only [RecGlobalType.participants, Finset.mem_insert] at h
    rcases h with h | h | h
    · exact ⟨0, .msgHere (Or.inl h)⟩
    · exact ⟨0, .msgHere (Or.inr h)⟩
    · obtain ⟨d, hd⟩ := RecGlobalType.occ_of_mem n h
      exact ⟨d + 1, .msgNext hd⟩
  | .choice p q bs, h => by
    simp only [RecGlobalType.participants, Finset.mem_insert] at h
    rcases h with h | h | h
    · exact ⟨0, .choiceHere (Or.inl h)⟩
    · exact ⟨0, .choiceHere (Or.inr h)⟩
    · obtain ⟨l, v, hv, d, hd⟩ := RecGlobalType.Branches.occ_of_mem bs h
      exact ⟨d + 1, .choiceNext hv hd⟩
  | .mu b, h => by
    obtain ⟨d, hd⟩ := RecGlobalType.occ_of_mem b h
    exact ⟨d + 1, .mu hd⟩
  | .var _, h => by simp [RecGlobalType.participants] at h

/-- Every participant of a branch list occurs in one of its entries. -/
private theorem RecGlobalType.Branches.occ_of_mem {P S L : Type} [DecidableEq P] {r : P} :
    ∀ (bs : RecGlobalType.Branches P S L), r ∈ bs.participants →
      ∃ l v, (l, v) ∈ bs.entries ∧ ∃ d, RecGlobalType.Occ r v d
  | .nil, h => by simp [RecGlobalType.Branches.participants] at h
  | .cons label hd tl, h => by
    simp only [RecGlobalType.Branches.participants, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨d, hdd⟩ := RecGlobalType.occ_of_mem hd h
      exact ⟨label, hd, by simp [RecType.Branches.entries], d, hdd⟩
    · obtain ⟨l, v, hv, d, hdd⟩ := RecGlobalType.Branches.occ_of_mem tl h
      exact ⟨l, v, by simp [RecType.Branches.entries, hv], d, hdd⟩
end

/-- Entries of a substituted branch list are substituted entries. -/
private theorem RecGlobalType.Branches.mem_entries_substAt {P S L : Type} :
    ∀ (bs : RecGlobalType.Branches P S L) (k : Nat) (w : RecGlobalType P S L) (l : L)
      (v : RecGlobalType P S L), (l, v) ∈ bs.entries →
        (l, v.substAt k w) ∈ (bs.substAt k w).entries
  | .nil, _, _, _, _, h => by simp [RecType.Branches.entries] at h
  | .cons label hd tl, k, w, l, v, h => by
    simp only [RecType.Branches.entries, List.mem_cons, Prod.mk.injEq] at h
    simp only [RecType.Branches.substAt, RecType.Branches.entries, List.mem_cons,
      Prod.mk.injEq]
    rcases h with ⟨rfl, rfl⟩ | h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (RecGlobalType.Branches.mem_entries_substAt tl k w l v h)

/-- Substitution keeps syntactic occurrences at their depth. -/
private theorem RecGlobalType.Occ.substAt {P S L : Type} {r : P} {G : RecGlobalType P S L}
    {d : Nat} (h : RecGlobalType.Occ r G d) :
    ∀ (k : Nat) (w : RecGlobalType P S L), RecGlobalType.Occ r (G.substAt k w) d := by
  induction h with
  | msgHere h => exact fun _ _ => .msgHere h
  | choiceHere h => exact fun _ _ => .choiceHere h
  | msgNext _ ih => exact fun k w => .msgNext (ih k w)
  | choiceNext hv _ ih =>
    exact fun k w => .choiceNext (RecGlobalType.Branches.mem_entries_substAt _ k w _ _ hv)
      (ih k w)
  | mu _ ih => exact fun k w => .mu (ih (k + 1) (w.liftAt 0))

/-- A syntactic occurrence in a closed, guarded, label-valid type is the involvement of a
reachable continuation. -/
private theorem RecGlobalType.involved_of_occ {P S L : Type} [DecidableEq L] {r : P} :
    ∀ (d : Nat) (G : RecGlobalType P S L), G.Closed → G.Guarded → G.LabelsValid →
      RecGlobalType.Occ r G d →
        ∃ G' : RecGlobalType P S L, RecGlobalType.obsLTS.CanReach G G' ∧ G'.HeadInv r := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro G hc hg hl ho
    cases ho with
    | msgHere h =>
      refine ⟨_, _root_.Cslib.LTS.CanReach.refl _ _, ?_⟩
      rcases h with rfl | rfl
      · exact Or.inl ⟨_, _, _, rfl⟩
      · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
    | choiceHere h =>
      refine ⟨_, _root_.Cslib.LTS.CanReach.refl _ _, ?_⟩
      rcases h with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))
    | @msgNext p q u n d' hn =>
      have he : RecType.ObsEdge (.msg p q u n) (.msg p q u) n := .act rfl
      obtain ⟨hc', hg'⟩ := RecGlobalType.Good.obsEdge ⟨hc, hg⟩ he
      obtain ⟨X, hX, hi⟩ := ih d' (Nat.lt_succ_self _) n hc' hg'
        (RecGlobalType.labelsValid_obsEdge hl he) hn
      exact ⟨X, RecGlobalType.canReach_cons he hX, hi⟩
    | @choiceNext p q bs l v d' hm hv =>
      have hlook : bs.lookup l = some v := by
        cases hl with
        | choice _ hb => exact RecGlobalType.Branches.lookup_of_mem_entries _ _ _ hb hm
      have he : RecType.ObsEdge (RecGlobalType.choice p q bs) (RecGlobalType.Obs.choice p q l) v :=
          .choice rfl hlook
      obtain ⟨hc', hg'⟩ := RecGlobalType.Good.obsEdge ⟨hc, hg⟩ he
      obtain ⟨X, hX, hi⟩ := ih d' (Nat.lt_succ_self _) v hc' hg'
        (RecGlobalType.labelsValid_obsEdge hl he) hv
      exact ⟨X, RecGlobalType.canReach_cons he hX, hi⟩
    | @mu b d' hb =>
      have hu := RecGlobalType.closed_unfold hc
      have hgu := RecGlobalType.guarded_unfold hc hg
      have hlu := RecGlobalType.labelsValid_unfold hl
      obtain ⟨X, hX, hi⟩ := ih d' (Nat.lt_succ_self _) _ hu hgu hlu
        (RecGlobalType.Occ.substAt hb 0 (.mu b))
      obtain ⟨X', hX', hs⟩ := RecGlobalType.canReach_of_treeEq
        (RecType.TreeEq.symm (RecGlobalType.treeEq_unfold hc hg)) hX
      exact ⟨X', hX', RecGlobalType.headInv_of_treeEq hs hi⟩

/-- On closed, guarded, label-valid types, the participants are exactly the roles involved at
some reachable continuation. -/
private theorem RecGlobalType.mem_participants_iff {P S L : Type} [DecidableEq P]
    [DecidableEq L] {r : P} {G : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded)
    (hl : G.LabelsValid) :
    r ∈ G.participants ↔
      ∃ G' : RecGlobalType P S L, RecGlobalType.obsLTS.CanReach G G' ∧ G'.HeadInv r := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := RecGlobalType.occ_of_mem G h
    exact RecGlobalType.involved_of_occ d G hc hg hl hd
  · rintro ⟨G', hG', hi⟩
    exact RecGlobalType.participants_canReach hG'
      (RecGlobalType.mem_participants_of_headInv hi)

/-- Tree-equal closed, guarded, label-valid presentations have the same participants. -/
theorem RecGlobalType.participants_eq_of_treeEq {P S L : Type} [DecidableEq P]
    [DecidableEq L] {G G' : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded)
    (hl : G.LabelsValid) (hc' : G'.Closed) (hg' : G'.Guarded) (hl' : G'.LabelsValid)
    (h : G.TreeEq G') : G.participants = G'.participants := by
  ext r
  rw [RecGlobalType.mem_participants_iff hc hg hl, RecGlobalType.mem_participants_iff hc' hg' hl']
  constructor
  · rintro ⟨X, hX, hi⟩
    obtain ⟨X', hX', hs⟩ := RecGlobalType.canReach_of_treeEq h hX
    exact ⟨X', hX', RecGlobalType.headInv_of_treeEq hs hi⟩
  · rintro ⟨X, hX, hi⟩
    obtain ⟨X', hX', hs⟩ := RecGlobalType.canReach_of_treeEq (RecType.TreeEq.symm h) hX
    exact ⟨X', hX', RecGlobalType.headInv_of_treeEq hs hi⟩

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

/-- Reachability under a successor function, from a list of start nodes. -/
private inductive RecGlobalType.Graph.Reach {P S L : Type} {graph : RecGlobalType.Graph P S L}
    (next : Fin graph.size → List (Fin graph.size)) (start : List (Fin graph.size)) :
    Fin graph.size → Prop where
  | base {x : Fin graph.size} : x ∈ start → RecGlobalType.Graph.Reach next start x
  | step {x y : Fin graph.size} : RecGlobalType.Graph.Reach next start x → y ∈ next x →
    RecGlobalType.Graph.Reach next start y

/-- Reachability is transitive through an intermediate node. -/
private theorem RecGlobalType.Graph.Reach.trans {P S L : Type} {graph : RecGlobalType.Graph P S L}
    {next : Fin graph.size → List (Fin graph.size)} {start : List (Fin graph.size)}
    {x y : Fin graph.size} (h : RecGlobalType.Graph.Reach next start x)
    (h' : RecGlobalType.Graph.Reach next [x] y) : RecGlobalType.Graph.Reach next start y := by
  induction h' with
  | base hx =>
    rw [List.mem_singleton] at hx
    exact hx ▸ h
  | step _ hy ih => exact .step ih hy

/-- Reachability from a list is reachability from one of its elements. -/
private theorem RecGlobalType.Graph.reach_iff_exists {P S L : Type}
    {graph : RecGlobalType.Graph P S L} {next : Fin graph.size → List (Fin graph.size)}
    {start : List (Fin graph.size)} {x : Fin graph.size} :
    RecGlobalType.Graph.Reach next start x ↔ ∃ w ∈ start, RecGlobalType.Graph.Reach next [w] x := by
  constructor
  · intro h
    induction h with
    | base hx => exact ⟨_, hx, .base List.mem_cons_self⟩
    | step _ hy ih =>
      obtain ⟨w, hw, hr⟩ := ih
      exact ⟨w, hw, .step hr hy⟩
  · rintro ⟨w, hw, hr⟩
    exact RecGlobalType.Graph.Reach.trans (.base hw) hr

/-- Every node in the result of `closure` was seen before or is reachable from the worklist. -/
private theorem RecGlobalType.Graph.closure_sound {P S L : Type} (graph : RecGlobalType.Graph P S L)
    (next : Fin graph.size → List (Fin graph.size)) :
    ∀ (fuel : Nat) (work seen : List (Fin graph.size)) (x : Fin graph.size),
      x ∈ graph.closure next fuel work seen →
        x ∈ seen ∨ RecGlobalType.Graph.Reach next work x
  | 0, _, _, _, h => Or.inl h
  | _ + 1, [], _, _, h => Or.inl h
  | fuel + 1, w :: rest, seen, x, h => by
    simp only [RecGlobalType.Graph.closure] at h
    split at h
    · rcases RecGlobalType.Graph.closure_sound graph next fuel rest seen x h with h | h
      · exact Or.inl h
      · obtain ⟨w', hw', hr⟩ := RecGlobalType.Graph.reach_iff_exists.1 h
        exact Or.inr (RecGlobalType.Graph.reach_iff_exists.2
          ⟨w', List.mem_cons_of_mem _ hw', hr⟩)
    · rcases RecGlobalType.Graph.closure_sound graph next fuel (next w ++ rest) (w :: seen) x h
        with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inr (.base List.mem_cons_self)
        · exact Or.inl h
      · obtain ⟨w', hw', hr⟩ := RecGlobalType.Graph.reach_iff_exists.1 h
        rcases List.mem_append.1 hw' with hw' | hw'
        · exact Or.inr (RecGlobalType.Graph.Reach.trans
            (.step (.base List.mem_cons_self) hw') hr)
        · exact Or.inr (RecGlobalType.Graph.reach_iff_exists.2
            ⟨w', List.mem_cons_of_mem _ hw', hr⟩)

/-- With enough fuel, `closure` keeps the seen nodes and the worklist and returns a set closed
under the successor function, provided the seen nodes are closed up to the worklist. -/
private theorem RecGlobalType.Graph.closure_complete {P S L : Type}
    (graph : RecGlobalType.Graph P S L) (next : Fin graph.size → List (Fin graph.size)) (B : Nat)
    (hB : ∀ x, (next x).length ≤ B) :
    ∀ (fuel : Nat) (work seen : List (Fin graph.size)),
      work.length + B * (Finset.univ.filter (fun x : Fin graph.size => x ∉ seen)).card < fuel →
      (∀ y ∈ seen, ∀ z ∈ next y, z ∈ seen ∨ z ∈ work) →
      (∀ x ∈ seen, x ∈ graph.closure next fuel work seen) ∧
        (∀ x ∈ work, x ∈ graph.closure next fuel work seen) ∧
        ∀ y ∈ graph.closure next fuel work seen, ∀ z ∈ next y,
          z ∈ graph.closure next fuel work seen
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], seen, _, hinv => by
    simp only [RecGlobalType.Graph.closure]
    refine ⟨fun x hx => hx, fun x hx => by simp at hx, fun y hy z hz => ?_⟩
    rcases hinv y hy z hz with h | h
    · exact h
    · simp at h
  | fuel + 1, w :: rest, seen, hfuel, hinv => by
    simp only [RecGlobalType.Graph.closure]
    split
    · rename_i hcon
      have hw : w ∈ seen := List.contains_iff_mem.1 hcon
      have ih := RecGlobalType.Graph.closure_complete graph next B hB fuel rest seen
        (by simp only [List.length_cons] at hfuel; omega) (fun y hy z hz => by
          rcases hinv y hy z hz with h | h
          · exact Or.inl h
          · rcases List.mem_cons.1 h with rfl | h
            · exact Or.inl hw
            · exact Or.inr h)
      refine ⟨ih.1, fun x hx => ?_, ih.2.2⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ih.1 _ hw
      · exact ih.2.1 x hx
    · rename_i hcon
      have hw : w ∉ seen := fun hm => hcon (List.contains_iff_mem.2 hm)
      have hmem : w ∈ Finset.univ.filter (fun x : Fin graph.size => x ∉ seen) := by simpa using hw
      have hcard : (Finset.univ.filter (fun x : Fin graph.size => x ∉ w :: seen)).card + 1 =
          (Finset.univ.filter (fun x : Fin graph.size => x ∉ seen)).card := by
        rw [← Finset.card_erase_add_one hmem]
        congr 1
        apply congrArg
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, List.mem_cons,
          not_or]
      have hlen := hB w
      have ih := RecGlobalType.Graph.closure_complete graph next B hB fuel (next w ++ rest)
        (w :: seen) (by
          simp only [List.length_cons] at hfuel
          rw [List.length_append]
          rw [← hcard, Nat.mul_add, Nat.mul_one] at hfuel
          omega) (fun y hy z hz => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact Or.inr (List.mem_append_left _ hz)
          · rcases hinv y hy z hz with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · rcases List.mem_cons.1 h with rfl | h
              · exact Or.inl List.mem_cons_self
              · exact Or.inr (List.mem_append_right _ h))
      refine ⟨fun x hx => ih.1 x (List.mem_cons_of_mem _ hx), fun x hx => ?_, ih.2.2⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ih.1 _ List.mem_cons_self
      · exact ih.2.1 x (List.mem_append_right _ hx)

/-- `maxOut` bounds the number of successors of every node. -/
private theorem RecGlobalType.Graph.length_le_maxOut {P S L : Type}
    (graph : RecGlobalType.Graph P S L) (next : Fin graph.size → List (Fin graph.size))
    (x : Fin graph.size) : (next x).length ≤ graph.maxOut next := by
  have key : ∀ (l : List (Fin graph.size)) (init : Nat),
      init ≤ l.foldl (fun bound position => max bound (next position).length) init ∧
        ∀ p ∈ l, (next p).length ≤
          l.foldl (fun bound position => max bound (next position).length) init := by
    intro l
    induction l with
    | nil => exact fun init => ⟨le_rfl, fun p hp => by simp at hp⟩
    | cons a rest ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init (next a).length)
      refine ⟨le_trans (le_max_left _ _) h1, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact le_trans (le_max_right _ _) h1
      · exact h2 p hp
  exact (key graph.nodes 0).2 x (List.mem_finRange x)

/-- `reachFrom` computes exactly the nodes reachable from its start list. -/
private theorem RecGlobalType.Graph.mem_reachFrom {P S L : Type}
    (graph : RecGlobalType.Graph P S L) (next : Fin graph.size → List (Fin graph.size))
    (start : List (Fin graph.size)) (x : Fin graph.size) :
    x ∈ graph.reachFrom next start ↔ RecGlobalType.Graph.Reach next start x := by
  constructor
  · intro h
    rcases RecGlobalType.Graph.closure_sound graph next _ start [] x h with h | h
    · simp at h
    · exact h
  · intro h
    have hc := RecGlobalType.Graph.closure_complete graph next (graph.maxOut next)
      (RecGlobalType.Graph.length_le_maxOut graph next)
      (start.length + graph.size * (graph.maxOut next + 1) + 1) start [] (by
        have hU := Finset.card_filter_le (Finset.univ : Finset (Fin graph.size))
          (fun x : Fin graph.size => x ∉ ([] : List (Fin graph.size)))
        rw [Finset.card_univ, Fintype.card_fin] at hU
        have := Nat.mul_le_mul_left (graph.maxOut next) hU
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm graph.size]
        omega) (fun y hy => by simp at hy)
    induction h with
    | base hx => exact hc.2.1 _ hx
    | step _ hy ih => exact hc.2.2 _ ih _ hy

/-- `List.lookup` on a cons entry, as an `if` on the label. -/
private theorem lookup_cons_ite' {L α : Type} [DecidableEq L] (label entryLabel : L)
    (value : α) (rest : List (L × α)) :
    List.lookup label ((entryLabel, value) :: rest) =
      if label = entryLabel then some value else List.lookup label rest := by
  by_cases h : label = entryLabel
  · subst h
    simp
  · simp [List.lookup, beq_eq_false_iff_ne.2 h, h]

/-- A type and a node of a global binding graph are bisimilar observation states. -/
private abbrev RecGlobalType.Graph.Sim {P S L : Type} [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) (G : RecGlobalType P S L) (x : Fin graph.size) : Prop :=
  _root_.Cslib.LTS.Bisimilarity RecGlobalType.obsLTS graph.obsLTS G x

/-- Inversion of a graph edge by its observation. -/
private theorem RecGlobalType.Graph.edge_inv {P S L : Type} [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {x y : Fin graph.size} {obs : RecGlobalType.Obs P S L}
    (h : graph.Edge x obs y) :
    (obs = .done ∧ graph.head x = some .end ∧ y = x) ∨
    (∃ p q u, obs = .msg p q u ∧ graph.head x = some (.msg p q u y)) ∨
    (∃ p q targets, obs = .choiceHead p q ∧ graph.head x =
        some (RecGlobalType.Node.choice p q targets) ∧
      y = x) ∨
    ∃ p q targets l, obs = .choice p q l ∧ graph.head x =
        some (RecGlobalType.Node.choice p q targets) ∧
      List.lookup l targets = some y := by
  cases h with
  | done h => exact Or.inl ⟨rfl, h, rfl⟩
  | act h => exact Or.inr (Or.inl ⟨_, _, _, rfl, h⟩)
  | choiceHead h => exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, h, rfl⟩))
  | choice h1 h2 => exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl, h1, h2⟩))

/-- Bisimilar states have corresponding heads: a closed guarded type and a graph node show the
same completion, message or choice head, with bisimilar continuations under every label. -/
private theorem RecGlobalType.Graph.sim_head {P S L : Type} [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {G : RecGlobalType P S L} {x : Fin graph.size}
    (hc : G.Closed) (hg : G.Guarded) (h : graph.Sim G x) :
    (G.hnf = .end ∧ graph.head x = some .end) ∨
    (∃ p q u G' x', G.hnf = .msg p q u G' ∧ graph.head x = some (.msg p q u x') ∧
      graph.Sim G' x') ∨
    ∃ p q bs targets, G.hnf = RecGlobalType.choice p q bs ∧ graph.head x =
        some (RecGlobalType.Node.choice p q targets) ∧
      (∀ l G_l, bs.lookup l = some G_l → ∃ x_l, List.lookup l targets = some x_l ∧
        graph.Sim G_l x_l) ∧
      ∀ l x_l, List.lookup l targets = some x_l → ∃ G_l, bs.lookup l = some G_l ∧
        graph.Sim G_l x_l := by
  rcases RecGlobalType.hnf_cases' hc hg with h1 | ⟨p, q, u, n, h1⟩ | ⟨p, q, bs, h1⟩
  · obtain ⟨y, hy, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
      (RecType.ObsEdge.done (G := G) h1)
    rcases RecGlobalType.Graph.edge_inv hy with ⟨-, h2, -⟩ | ⟨_, _, _, h2, -⟩ |
      ⟨_, _, _, h2, -⟩ | ⟨_, _, _, _, h2, -⟩
    · exact Or.inl ⟨h1, h2⟩
    all_goals cases h2
  · obtain ⟨y, hy, hs⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
      (RecType.ObsEdge.act (G := G) h1)
    rcases RecGlobalType.Graph.edge_inv hy with ⟨h2, -⟩ | ⟨_, _, _, h2, h3⟩ |
      ⟨_, _, _, h2, -⟩ | ⟨_, _, _, _, h2, -⟩
    · cases h2
    · cases h2
      exact Or.inr (Or.inl ⟨_, _, _, _, _, h1, h3, hs⟩)
    all_goals cases h2
  · obtain ⟨y, hy, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
      (RecType.ObsEdge.choiceHead (G := G) h1)
    rcases RecGlobalType.Graph.edge_inv hy with ⟨h2, -⟩ | ⟨_, _, _, h2, -⟩ |
      ⟨_, _, targets, h2, h3, -⟩ | ⟨_, _, _, _, h2, -⟩
    · cases h2
    · cases h2
    · cases h2
      refine Or.inr (Or.inr ⟨_, _, bs, targets, h1, h3, fun l G_l hl => ?_, fun l x_l hl => ?_⟩)
      · obtain ⟨z, hz, hs⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
          (RecType.ObsEdge.choice (G := G) h1 hl)
        rcases RecGlobalType.Graph.edge_inv hz with ⟨h4, -⟩ | ⟨_, _, _, h4, -⟩ |
          ⟨_, _, _, h4, -⟩ | ⟨_, _, targets', _, h4, h5, h6⟩
        · cases h4
        · cases h4
        · cases h4
        · cases h4
          rw [h3] at h5
          simp only [Option.some.injEq, RecType.Node.choice.injEq] at h5
          obtain ⟨-, -, rfl⟩ := h5
          exact ⟨z, h6, hs⟩
      · obtain ⟨G_l, hz, hs⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
          (RecType.Graph.Edge.choice (graph := graph) h3 hl)
        cases hz with
        | choice h4 h5 =>
          rw [h1] at h4
          simp only [RecType.choice.injEq] at h4
          obtain ⟨-, -, rfl⟩ := h4
          exact ⟨G_l, h5, hs⟩
    · cases h2

/-- A found label belongs to an entry. -/
private theorem labelLookup_mem' {L α : Type} [DecidableEq L] (label : L) :
    ∀ (entries : List (L × α)) (value : α), List.lookup label entries = some value →
      (label, value) ∈ entries
  | [], _, h => by simp at h
  | (entryLabel, entryValue) :: rest, value, h => by
    by_cases hl : label = entryLabel
    · simp only [lookup_cons_ite', hl, ↓reduceIte, Option.some.injEq] at h
      subst h hl
      exact List.mem_cons_self
    · simp only [lookup_cons_ite', hl, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (labelLookup_mem' label rest value h)

/-- The successors of a graph node: the continuation of its message, or a continuation of its
choice found by label. -/
private theorem RecGlobalType.Graph.mem_succs {P S L : Type} [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {x y : Fin graph.size} :
    y ∈ graph.succs x ↔ (∃ p q u, graph.head x = some (.msg p q u y)) ∨
      ∃ p q targets l, graph.head x = some (RecGlobalType.Node.choice p q targets) ∧
        List.lookup l targets = some y := by
  unfold RecGlobalType.Graph.succs
  cases h : graph.head x with
  | none => simp
  | some node =>
    cases node with
    | «end» => simp
    | act hd' n => obtain ⟨p, q, u⟩ := hd'; simp [eq_comm]
    | choice hd' targets =>
      obtain ⟨p, q⟩ := hd'
      simp only [List.mem_filterMap, Option.some.injEq, RecType.Node.choice.injEq,
        reduceCtorEq, exists_false, false_or, Prod.mk.injEq, and_assoc]
      constructor
      · rintro ⟨e, -, he⟩
        exact ⟨p, q, targets, e.1, rfl, rfl, rfl, he⟩
      · rintro ⟨_, _, _, l, rfl, rfl, rfl, hl⟩
        exact ⟨(l, y), labelLookup_mem' l targets y hl, hl⟩
    | «alias» t => simp

/-- A continuation step of a type is matched by a successor of a bisimilar node. -/
private theorem RecGlobalType.Graph.sim_succ {P S L : Type} [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {G G' : RecGlobalType P S L} {x : Fin graph.size}
    (hc : G.Closed) (hg : G.Guarded) (h : graph.Sim G x) (hs : RecGlobalType.Succ G G') :
    ∃ x', x' ∈ graph.succs x ∧ graph.Sim G' x' := by
  rcases RecGlobalType.Graph.sim_head hc hg h with ⟨h1, -⟩ |
    ⟨p, q, u, n, x', h1, h2, h3⟩ | ⟨p, q, bs, targets, h1, h2, h3, -⟩ <;>
    rcases hs with ⟨_, _, _, hs⟩ | ⟨_, _, bs', l, hs, hl⟩
  · rw [h1] at hs; cases hs
  · rw [h1] at hs; cases hs
  · rw [h1] at hs
    simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at hs
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
    exact ⟨x', RecGlobalType.Graph.mem_succs.2 (Or.inl ⟨_, _, _, h2⟩), h3⟩
  · rw [h1] at hs; cases hs
  · rw [h1] at hs; cases hs
  · rw [h1] at hs
    simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    obtain ⟨x_l, hx, hsim⟩ := h3 l G' hl
    exact ⟨x_l, RecGlobalType.Graph.mem_succs.2 (Or.inr ⟨_, _, _, _, h2, hx⟩), hsim⟩

/-- A successor of a node is matched by a continuation step of a bisimilar type. -/
private theorem RecGlobalType.Graph.sim_succ_rev {P S L : Type} [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {G : RecGlobalType P S L} {x x' : Fin graph.size}
    (h : graph.Sim G x) (hs : x' ∈ graph.succs x) :
    ∃ G', RecGlobalType.Succ G G' ∧ graph.Sim G' x' := by
  rcases RecGlobalType.Graph.mem_succs.1 hs with ⟨p, q, u, hx⟩ | ⟨p, q, targets, l, hx, hl⟩
  · obtain ⟨G', he, hsim⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
      (RecType.Graph.Edge.act (graph := graph) hx)
    cases he with
    | act h1 => exact ⟨G', Or.inl ⟨_, _, _, h1⟩, hsim⟩
  · obtain ⟨G', he, hsim⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
      (RecType.Graph.Edge.choice (graph := graph) hx hl)
    cases he with
    | choice h1 h2 => exact ⟨G', Or.inr ⟨_, _, _, _, h1, h2⟩, hsim⟩

/-- Reachability of a closed guarded type is matched in a bisimilar graph. -/
private theorem RecGlobalType.Graph.sim_canReach {P S L : Type} [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {G G' : RecGlobalType P S L} {x : Fin graph.size}
    (hG : G.Good) (h : graph.Sim G x) (hr : RecGlobalType.obsLTS.CanReach G G') :
    ∃ x', RecGlobalType.Graph.Reach graph.succs [x] x' ∧ graph.Sim G' x' := by
  refine RecGlobalType.canReach_induction
    (fun A => ∃ x', RecGlobalType.Graph.Reach graph.succs [x] x' ∧ graph.Sim A x')
    ⟨x, .base List.mem_cons_self, h⟩ (fun A B hA ⟨x', hx', hs⟩ hAB => ?_) hr
  obtain ⟨hc, hg⟩ := RecGlobalType.Good.canReach hG hA
  obtain ⟨x'', hx'', hs'⟩ := RecGlobalType.Graph.sim_succ hc hg hs hAB
  exact ⟨x'', .step hx' hx'', hs'⟩

/-- Reachability in a graph is matched by a bisimilar closed guarded type. -/
private theorem RecGlobalType.Graph.sim_reach {P S L : Type} [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {G : RecGlobalType P S L} {x x' : Fin graph.size}
    (h : graph.Sim G x) (hr : RecGlobalType.Graph.Reach graph.succs [x] x') :
    ∃ G', RecGlobalType.obsLTS.CanReach G G' ∧ graph.Sim G' x' := by
  induction hr with
  | base hx =>
    rw [List.mem_singleton] at hx
    exact ⟨G, _root_.Cslib.LTS.CanReach.refl _ G, hx ▸ h⟩
  | step _ hy ih =>
    obtain ⟨A, hA, hs⟩ := ih
    obtain ⟨B, hAB, hs'⟩ := RecGlobalType.Graph.sim_succ_rev hs hy
    exact ⟨B, RecGlobalType.canReach_succ hA hAB, hs'⟩

/-- `r` is involved at a closed guarded type exactly when it is involved at a bisimilar node. -/
private theorem RecGlobalType.Graph.involved_iff {P S L : Type} [DecidableEq P] [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {G : RecGlobalType P S L} {x : Fin graph.size}
    (hc : G.Closed) (hg : G.Guarded) (h : graph.Sim G x) (r : P) :
    G.Involved r ↔ graph.involvedB r x = true := by
  unfold RecGlobalType.Involved RecGlobalType.Graph.involvedB
  rcases RecGlobalType.Graph.sim_head hc hg h with ⟨h1, h2⟩ |
    ⟨p, q, u, n, x', h1, h2, -⟩ | ⟨p, q, bs, targets, h1, h2, -⟩ <;> rw [h1, h2]
  · simp only [reduceCtorEq, exists_false, or_self, Bool.false_eq_true]
  · simp only [RecType.act.injEq, exists_and_left, ↓existsAndEq, and_true,
      exists_and_right, true_and, reduceCtorEq, exists_false, or_self, or_false,
      Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq, and_assoc]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  · simp only [reduceCtorEq, exists_false, RecType.choice.injEq, exists_and_left,
      ↓existsAndEq, and_true, exists_and_right, true_and, false_or, Bool.or_eq_true,
      decide_eq_true_eq, Prod.mk.injEq, and_assoc]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

/-- Nodes from which a node involving `r` is reachable. -/
private theorem RecGlobalType.Graph.mem_activeNodes {P S L : Type} [DecidableEq P]
    [DecidableEq L] (graph : RecGlobalType.Graph P S L) (r : P) (x : Fin graph.size) :
    x ∈ graph.activeNodes r ↔
      ∃ y, RecGlobalType.Graph.Reach graph.succs [x] y ∧ graph.involvedB r y = true := by
  unfold RecGlobalType.Graph.activeNodes
  simp only [List.mem_filter, RecGlobalType.Graph.nodes, List.mem_finRange, true_and,
    List.any_eq_true, RecGlobalType.Graph.mem_reachFrom]

/-- A closed guarded type is dormant for `r` exactly when a bisimilar node is not active. -/
private theorem RecGlobalType.Graph.dormant_iff {P S L : Type} [DecidableEq P] [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {G : RecGlobalType P S L} {x : Fin graph.size}
    (hG : G.Good) (h : graph.Sim G x) (r : P) :
    G.Dormant r ↔ x ∉ graph.activeNodes r := by
  rw [RecGlobalType.Graph.mem_activeNodes]
  unfold RecGlobalType.Dormant
  constructor
  · rintro hd ⟨y, hy, hi⟩
    obtain ⟨G', hG', hs⟩ := RecGlobalType.Graph.sim_reach h hy
    obtain ⟨hc, hg⟩ := RecGlobalType.Good.canReach hG hG'
    exact hd ⟨G', hG', (RecGlobalType.Graph.involved_iff hc hg hs r).2 hi⟩
  · rintro hn ⟨G', hG', hi⟩
    obtain ⟨y, hy, hs⟩ := RecGlobalType.Graph.sim_canReach hG h hG'
    obtain ⟨hc, hg⟩ := RecGlobalType.Good.canReach hG hG'
    exact hn ⟨y, hy, (RecGlobalType.Graph.involved_iff hc hg hs r).1 hi⟩

/-- A label is among the labels of a global branch list exactly when `lookup` finds it. -/
private theorem RecGlobalType.Branches.mem_labels_iff {P S L : Type} [DecidableEq L] :
    ∀ (bs : RecGlobalType.Branches P S L) (l : L), l ∈ bs.labels ↔ ∃ v, bs.lookup l = some v
  | .nil, _ => by simp [RecType.Branches.labels, RecType.Branches.entries,
      RecType.Branches.lookup]
  | .cons label head tail, l => by
    have ih := RecGlobalType.Branches.mem_labels_iff tail l
    simp only [RecType.Branches.labels, RecType.Branches.entries,
      List.map_cons, List.mem_cons, RecType.Branches.lookup] at ih ⊢
    by_cases hl : l = label
    · simp [hl]
    · simp only [hl, false_or, ↓reduceIte]
      exact ih

/-- A label is among the labels of a local branch list exactly when `lookup` finds it. -/
private theorem RecLocalType.Branches.mem_labels_iff {P S L : Type} [DecidableEq L] :
    ∀ (bs : RecLocalType.Branches P S L) (l : L), l ∈ bs.labels ↔ ∃ v, bs.lookup l = some v
  | .nil, _ => by simp [RecType.Branches.labels, RecType.Branches.entries,
      RecType.Branches.lookup]
  | .cons label head tail, l => by
    have ih := RecLocalType.Branches.mem_labels_iff tail l
    simp only [RecType.Branches.labels, RecType.Branches.entries,
      List.map_cons, List.mem_cons, RecType.Branches.lookup] at ih ⊢
    by_cases hl : l = label
    · simp [hl]
    · simp only [hl, false_or, ↓reduceIte]
      exact ih

/-- A projection layer is monotone in the relation on continuations. -/
private theorem RecGlobalType.ProjLeaf.mono' {P S L : Type} [DecidableEq L]
    {R R' : RecGlobalType P S L → RecLocalType P S L → Prop} {r : P}
    (hRR : ∀ A B, R A B → R' A B) {G : RecGlobalType P S L} {T : RecLocalType P S L}
    (h : RecGlobalType.ProjLeaf R r G T) : RecGlobalType.ProjLeaf R' r G T := by
  induction h with
  | dormant hd hT => exact .dormant hd hT
  | send h1 hq hT hR => exact .send h1 hq hT (hRR _ _ hR)
  | recv h1 hp hT hR => exact .recv h1 hp hT (hRR _ _ hR)
  | select h1 hq hT hl hc => exact .select h1 hq hT hl fun l a b ha hb => hRR _ _ (hc l a b ha hb)
  | branch h1 hp hT hl hc => exact .branch h1 hp hT hl fun l a b ha hb => hRR _ _ (hc l a b ha hb)
  | silentMsg h1 hp hq hd _ ih => exact .silentMsg h1 hp hq hd ih
  | silentChoice h1 hp hq hd hne _ ih => exact .silentChoice h1 hp hq hd hne ih

/-- A head involving `r` makes `r` involved. -/
private theorem RecGlobalType.involved_of_msg_left {P S L : Type} {G G' : RecGlobalType P S L}
    {r q : P} {u : S} (h : G.hnf = .msg r q u G') : G.Involved r :=
  Or.inl ⟨q, u, G', h⟩

/-- A head involving `r` makes `r` involved. -/
private theorem RecGlobalType.involved_of_msg_right {P S L : Type} {G G' : RecGlobalType P S L}
    {p r : P} {u : S} (h : G.hnf = .msg p r u G') : G.Involved r :=
  Or.inr (Or.inl ⟨p, u, G', h⟩)

/-- A head involving `r` makes `r` involved. -/
private theorem RecGlobalType.involved_of_choice_left {P S L : Type} {G : RecGlobalType P S L}
    {r q : P} {bs : RecGlobalType.Branches P S L} (h : G.hnf =
        RecGlobalType.choice r q bs) : G.Involved r :=
  Or.inr (Or.inr (Or.inl ⟨q, bs, h⟩))

/-- A head involving `r` makes `r` involved. -/
private theorem RecGlobalType.involved_of_choice_right {P S L : Type} {G : RecGlobalType P S L}
    {p r : P} {bs : RecGlobalType.Branches P S L} (h : G.hnf =
        RecGlobalType.choice p r bs) : G.Involved r :=
  Or.inr (Or.inr (Or.inr ⟨p, bs, h⟩))

/-- An involved role is not dormant. -/
private theorem RecGlobalType.not_dormant_of_involved {P S L : Type} [DecidableEq L] {r : P}
    {G : RecGlobalType P S L} (h : G.Involved r) : ¬ G.Dormant r :=
  fun hd => hd ⟨G, _root_.Cslib.LTS.CanReach.refl _ G, h⟩

/-- Dormancy is kept along continuation steps. -/
private theorem RecGlobalType.Dormant.succ {P S L : Type} [DecidableEq L] {r : P}
    {G G' : RecGlobalType P S L} (hd : G.Dormant r) (hs : RecGlobalType.Succ G G') :
    G'.Dormant r := by
  rintro ⟨G'', ⟨μs, hm⟩, hi⟩
  obtain ⟨obs, he⟩ := hs.obsEdge
  exact hd ⟨G'', ⟨obs :: μs, .stepL he hm⟩, hi⟩

/-- Inversion of local observation edges. -/
private theorem RecLocalType.obsEdge_send_inv {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} {q : P} {u : S} (h : RecType.ObsEdge T (.send q u) T') :
    T.hnf = .send q u T' := by
  cases h with
  | act h => exact h

/-- Inversion of local observation edges. -/
private theorem RecLocalType.obsEdge_recv_inv {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} {p : P} {u : S} (h : RecType.ObsEdge T (.recv p u) T') :
    T.hnf = .recv p u T' := by
  cases h with
  | act h => exact h

/-- Inversion of local observation edges. -/
private theorem RecLocalType.obsEdge_done_inv {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} (h : RecType.ObsEdge T .done T') : T.hnf = .end := by
  cases h with
  | done h => exact h

/-- Inversion of local observation edges. -/
private theorem RecLocalType.obsEdge_selectHead_inv {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} {q : P} (h : RecType.ObsEdge T (.selectHead q) T') :
    ∃ ts, T.hnf = .select q ts := by
  cases h with
  | choiceHead h => exact ⟨_, h⟩

/-- Inversion of local observation edges. -/
private theorem RecLocalType.obsEdge_branchHead_inv {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} {p : P} (h : RecType.ObsEdge T (.branchHead p) T') :
    ∃ ts, T.hnf = .branch p ts := by
  cases h with
  | choiceHead h => exact ⟨_, h⟩

/-- Inversion of local observation edges. -/
private theorem RecLocalType.obsEdge_select_inv {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} {q : P} {l : L} (h : RecType.ObsEdge T (.select q l) T') :
    ∃ ts, T.hnf = .select q ts ∧ ts.lookup l = some T' := by
  cases h with
  | choice h1 h2 => exact ⟨_, h1, h2⟩

/-- Inversion of local observation edges. -/
private theorem RecLocalType.obsEdge_branch_inv {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} {p : P} {l : L} (h : RecType.ObsEdge T (.branch p l) T') :
    ∃ ts, T.hnf = .branch p ts ∧ ts.lookup l = some T' := by
  cases h with
  | choice h1 h2 => exact ⟨_, h1, h2⟩

/-- Tree-equal local types with a select head share its peer, label set and continuations. -/
private theorem RecLocalType.treeEq_select {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} {q : P} {ts : RecLocalType.Branches P S L}
    (h : T.TreeEq T') (hT : T.hnf = .select q ts) :
    ∃ ts', T'.hnf = .select q ts' ∧ (∀ l, l ∈ ts.labels ↔ l ∈ ts'.labels) ∧
      ∀ l A B, ts.lookup l = some A → ts'.lookup l = some B → A.TreeEq B := by
  obtain ⟨_, hy, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
    (RecType.ObsEdge.choiceHead (G := T) hT)
  obtain ⟨ts', hT'⟩ := RecLocalType.obsEdge_selectHead_inv hy
  refine ⟨ts', hT', fun l => ?_, fun l A B hA hB => ?_⟩
  · rw [RecLocalType.Branches.mem_labels_iff, RecLocalType.Branches.mem_labels_iff]
    constructor
    · rintro ⟨A, hA⟩
      obtain ⟨_, hy, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecType.ObsEdge.choice (G := T) hT hA)
      obtain ⟨ts'', h1, h2⟩ := RecLocalType.obsEdge_select_inv hy
      rw [hT'] at h1
      cases h1
      exact ⟨_, h2⟩
    · rintro ⟨B, hB⟩
      obtain ⟨_, hy, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
        (RecType.ObsEdge.choice (G := T') hT' hB)
      obtain ⟨ts'', h1, h2⟩ := RecLocalType.obsEdge_select_inv hy
      rw [hT] at h1
      cases h1
      exact ⟨_, h2⟩
  · obtain ⟨B', hy, hs⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
      (RecType.ObsEdge.choice (G := T) hT hA)
    obtain ⟨ts'', h1, h2⟩ := RecLocalType.obsEdge_select_inv hy
    rw [hT'] at h1
    cases h1
    rw [hB] at h2
    cases h2
    exact hs

/-- Tree-equal local types with a branch head share its peer, label set and continuations. -/
private theorem RecLocalType.treeEq_branch {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} {p : P} {ts : RecLocalType.Branches P S L}
    (h : T.TreeEq T') (hT : T.hnf = .branch p ts) :
    ∃ ts', T'.hnf = .branch p ts' ∧ (∀ l, l ∈ ts.labels ↔ l ∈ ts'.labels) ∧
      ∀ l A B, ts.lookup l = some A → ts'.lookup l = some B → A.TreeEq B := by
  obtain ⟨_, hy, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
    (RecType.ObsEdge.choiceHead (G := T) hT)
  obtain ⟨ts', hT'⟩ := RecLocalType.obsEdge_branchHead_inv hy
  refine ⟨ts', hT', fun l => ?_, fun l A B hA hB => ?_⟩
  · rw [RecLocalType.Branches.mem_labels_iff, RecLocalType.Branches.mem_labels_iff]
    constructor
    · rintro ⟨A, hA⟩
      obtain ⟨_, hy, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
        (RecType.ObsEdge.choice (G := T) hT hA)
      obtain ⟨ts'', h1, h2⟩ := RecLocalType.obsEdge_branch_inv hy
      rw [hT'] at h1
      cases h1
      exact ⟨_, h2⟩
    · rintro ⟨B, hB⟩
      obtain ⟨_, hy, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd h
        (RecType.ObsEdge.choice (G := T') hT' hB)
      obtain ⟨ts'', h1, h2⟩ := RecLocalType.obsEdge_branch_inv hy
      rw [hT] at h1
      cases h1
      exact ⟨_, h2⟩
  · obtain ⟨B', hy, hs⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
      (RecType.ObsEdge.choice (G := T) hT hA)
    obtain ⟨ts'', h1, h2⟩ := RecLocalType.obsEdge_branch_inv hy
    rw [hT'] at h1
    cases h1
    rw [hB] at h2
    cases h2
    exact hs

/-- Tree-equal local types with an end, send or receive head share it. -/
private theorem RecLocalType.treeEq_end {P S L : Type} [DecidableEq L]
    {T T' : RecLocalType P S L} (h : T.TreeEq T') (hT : T.hnf = .end) : T'.hnf = .end := by
  obtain ⟨_, hy, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
    (RecType.ObsEdge.done (G := T) hT)
  exact RecLocalType.obsEdge_done_inv hy

/-- Tree-equal local types with a send head share it. -/
private theorem RecLocalType.treeEq_send {P S L : Type} [DecidableEq L]
    {T T' A : RecLocalType P S L} {q : P} {u : S} (h : T.TreeEq T')
    (hT : T.hnf = .send q u A) : ∃ B, T'.hnf = .send q u B ∧ A.TreeEq B := by
  obtain ⟨B, hy, hs⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
    (RecType.ObsEdge.act (G := T) hT)
  exact ⟨B, RecLocalType.obsEdge_send_inv hy, hs⟩

/-- Tree-equal local types with a receive head share it. -/
private theorem RecLocalType.treeEq_recv {P S L : Type} [DecidableEq L]
    {T T' A : RecLocalType P S L} {p : P} {u : S} (h : T.TreeEq T')
    (hT : T.hnf = .recv p u A) : ∃ B, T'.hnf = .recv p u B ∧ A.TreeEq B := by
  obtain ⟨B, hy, hs⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst h
    (RecType.ObsEdge.act (G := T) hT)
  exact ⟨B, RecLocalType.obsEdge_recv_inv hy, hs⟩

/-- A completion head makes every role dormant. -/
private theorem RecGlobalType.dormant_of_hnf_end {P S L : Type} [DecidableEq L] {r : P}
    {G : RecGlobalType P S L} (h : G.hnf = .end) : G.Dormant r := by
  rintro ⟨G', hr, hi⟩
  have key : G' = G := RecGlobalType.canReach_induction (fun A => A = G) rfl
    (fun A B _ hA hs => by
      subst hA
      rcases hs with ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs, _⟩ <;> rw [h] at hs <;> cases hs) hr
  subst key
  rcases hi with ⟨_, _, _, hi⟩ | ⟨_, _, _, hi⟩ | ⟨_, _, hi⟩ | ⟨_, _, hi⟩ <;> rw [h] at hi <;>
    cases hi

/-- Inversion of a projection layer at a dormant continuation. -/
private theorem RecGlobalType.ProjLeaf.inv_dormant' {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecLocalType P S L → Prop} {r : P} {G : RecGlobalType P S L}
    {T : RecLocalType P S L} (h : RecGlobalType.ProjLeaf R r G T) (hd : G.Dormant r) :
    T.hnf = .end := by
  cases h with
  | dormant _ hT => exact hT
  | send h1 =>
    exact absurd hd
      (RecGlobalType.not_dormant_of_involved (RecGlobalType.involved_of_msg_left h1))
  | recv h1 =>
    exact absurd hd
      (RecGlobalType.not_dormant_of_involved (RecGlobalType.involved_of_msg_right h1))
  | select h1 =>
    exact absurd hd
      (RecGlobalType.not_dormant_of_involved (RecGlobalType.involved_of_choice_left h1))
  | branch h1 =>
    exact absurd hd
      (RecGlobalType.not_dormant_of_involved (RecGlobalType.involved_of_choice_right h1))
  | silentMsg _ _ _ hnd _ => exact absurd hd hnd
  | silentChoice _ _ _ hnd _ _ => exact absurd hd hnd

/-- Inversion of a projection layer at a message sent by `r`. -/
private theorem RecGlobalType.ProjLeaf.inv_send' {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecLocalType P S L → Prop} {r q : P} {u : S}
    {G G' : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.ProjLeaf R r G T)
    (hG : G.hnf = .msg r q u G') (hq : q ≠ r) : ∃ T', T.hnf = .send q u T' ∧ R G' T' := by
  cases h with
  | send h1 _ hT hR =>
    rw [hG] at h1
    simp only [RecType.act.injEq, true_and, Prod.mk.injEq, and_assoc] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact ⟨_, hT, hR⟩
  | dormant hd _ =>
    exact absurd hd
      (RecGlobalType.not_dormant_of_involved (RecGlobalType.involved_of_msg_left hG))
  | recv h1 =>
    rw [hG] at h1
    simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h1
    exact absurd h1.2.1 hq
  | select h1 => rw [hG] at h1; cases h1
  | branch h1 => rw [hG] at h1; cases h1
  | silentMsg h1 hrp =>
    rw [hG] at h1
    simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h1
    exact absurd h1.1 hrp
  | silentChoice h1 => rw [hG] at h1; cases h1

/-- Inversion of a projection layer at a message received by `r`. -/
private theorem RecGlobalType.ProjLeaf.inv_recv' {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecLocalType P S L → Prop} {r p : P} {u : S}
    {G G' : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.ProjLeaf R r G T)
    (hG : G.hnf = .msg p r u G') (hp : p ≠ r) : ∃ T', T.hnf = .recv p u T' ∧ R G' T' := by
  cases h with
  | recv h1 _ hT hR =>
    rw [hG] at h1
    simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h1
    obtain ⟨rfl, -, rfl, rfl⟩ := h1
    exact ⟨_, hT, hR⟩
  | dormant hd _ =>
    exact absurd hd
      (RecGlobalType.not_dormant_of_involved (RecGlobalType.involved_of_msg_right hG))
  | send h1 hq _ _ =>
    rw [hG] at h1
    simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h1
    exact absurd h1.1 hp
  | select h1 => rw [hG] at h1; cases h1
  | branch h1 => rw [hG] at h1; cases h1
  | silentMsg h1 _ hrq =>
    rw [hG] at h1
    simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h1
    exact absurd h1.2.1 hrq
  | silentChoice h1 => rw [hG] at h1; cases h1

/-- Inversion of a projection layer at a choice made by `r`. -/
private theorem RecGlobalType.ProjLeaf.inv_select' {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecLocalType P S L → Prop} {r q : P}
    {G : RecGlobalType P S L} {bs : RecGlobalType.Branches P S L} {T : RecLocalType P S L}
    (h : RecGlobalType.ProjLeaf R r G T) (hG : G.hnf = RecGlobalType.choice r q bs) (hq : q ≠ r) :
    ∃ ts, T.hnf = .select q ts ∧ (∀ l, l ∈ bs.labels ↔ l ∈ ts.labels) ∧
      ∀ l G_l T_l, bs.lookup l = some G_l → ts.lookup l = some T_l → R G_l T_l := by
  cases h with
  | select h1 _ hT hl hc =>
    rw [hG] at h1
    simp only [RecType.choice.injEq, true_and, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨_, hT, hl, hc⟩
  | dormant hd _ =>
    exact absurd hd
      (RecGlobalType.not_dormant_of_involved (RecGlobalType.involved_of_choice_left hG))
  | branch h1 =>
    rw [hG] at h1
    simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h1
    exact absurd h1.2.1 hq
  | send h1 => rw [hG] at h1; cases h1
  | recv h1 => rw [hG] at h1; cases h1
  | silentMsg h1 => rw [hG] at h1; cases h1
  | silentChoice h1 hrp =>
    rw [hG] at h1
    simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h1
    exact absurd h1.1 hrp

/-- Inversion of a projection layer at a choice offered to `r`. -/
private theorem RecGlobalType.ProjLeaf.inv_branch' {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecLocalType P S L → Prop} {r p : P}
    {G : RecGlobalType P S L} {bs : RecGlobalType.Branches P S L} {T : RecLocalType P S L}
    (h : RecGlobalType.ProjLeaf R r G T) (hG : G.hnf = RecGlobalType.choice p r bs) (hp : p ≠ r) :
    ∃ ts, T.hnf = .branch p ts ∧ (∀ l, l ∈ bs.labels ↔ l ∈ ts.labels) ∧
      ∀ l G_l T_l, bs.lookup l = some G_l → ts.lookup l = some T_l → R G_l T_l := by
  cases h with
  | branch h1 _ hT hl hc =>
    rw [hG] at h1
    simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h1
    obtain ⟨rfl, -, rfl⟩ := h1
    exact ⟨_, hT, hl, hc⟩
  | dormant hd _ =>
    exact absurd hd
      (RecGlobalType.not_dormant_of_involved (RecGlobalType.involved_of_choice_right hG))
  | select h1 hq =>
    rw [hG] at h1
    simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h1
    exact absurd h1.1 hp
  | send h1 => rw [hG] at h1; cases h1
  | recv h1 => rw [hG] at h1; cases h1
  | silentMsg h1 => rw [hG] at h1; cases h1
  | silentChoice h1 _ hrq =>
    rw [hG] at h1
    simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h1
    exact absurd h1.2.1 hrq

/-- Inversion of a projection layer at a message silent for `r`. -/
private theorem RecGlobalType.ProjLeaf.inv_silentMsg' {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecLocalType P S L → Prop} {r p q : P} {u : S}
    {G G' : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.ProjLeaf R r G T)
    (hG : G.hnf = .msg p q u G') (hp : r ≠ p) (hq : r ≠ q) :
    (G.Dormant r ∧ T.hnf = .end) ∨ (¬ G.Dormant r ∧ RecGlobalType.ProjLeaf R r G' T) := by
  cases h with
  | dormant hd hT => exact Or.inl ⟨hd, hT⟩
  | silentMsg h1 _ _ hnd hpl =>
    rw [hG] at h1
    simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h1
    obtain ⟨-, -, -, rfl⟩ := h1
    exact Or.inr ⟨hnd, hpl⟩
  | send h1 =>
    rw [hG] at h1
    simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h1
    exact absurd h1.1.symm hp
  | recv h1 =>
    rw [hG] at h1
    simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h1
    exact absurd h1.2.1.symm hq
  | select h1 => rw [hG] at h1; cases h1
  | branch h1 => rw [hG] at h1; cases h1
  | silentChoice h1 => rw [hG] at h1; cases h1

/-- Inversion of a projection layer at a choice silent for `r`. -/
private theorem RecGlobalType.ProjLeaf.inv_silentChoice' {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecLocalType P S L → Prop} {r p q : P}
    {G : RecGlobalType P S L} {bs : RecGlobalType.Branches P S L} {T : RecLocalType P S L}
    (h : RecGlobalType.ProjLeaf R r G T) (hG : G.hnf = RecGlobalType.choice p q bs) (hp : r ≠ p)
    (hq : r ≠ q) :
    (G.Dormant r ∧ T.hnf = .end) ∨
      (¬ G.Dormant r ∧ bs ≠ .nil ∧
        ∀ l G_l, (l, G_l) ∈ bs.entries → RecGlobalType.ProjLeaf R r G_l T) := by
  cases h with
  | dormant hd hT => exact Or.inl ⟨hd, hT⟩
  | silentChoice h1 _ _ hnd hne hall =>
    rw [hG] at h1
    simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h1
    obtain ⟨-, -, rfl⟩ := h1
    exact Or.inr ⟨hnd, hne, hall⟩
  | select h1 =>
    rw [hG] at h1
    simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h1
    exact absurd h1.1.symm hp
  | branch h1 =>
    rw [hG] at h1
    simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h1
    exact absurd h1.2.1.symm hq
  | send h1 => rw [hG] at h1; cases h1
  | recv h1 => rw [hG] at h1; cases h1
  | silentMsg h1 => rw [hG] at h1; cases h1

/-- No projection layer exists at a principal self-interaction. -/
private theorem RecGlobalType.ProjLeaf.not_self' {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecLocalType P S L → Prop} {r : P} {G : RecGlobalType P S L}
    {T : RecLocalType P S L} (h : RecGlobalType.ProjLeaf R r G T)
    (hself : (∃ u next, G.hnf = .msg r r u next) ∨ ∃ bs, G.hnf =
        RecGlobalType.choice r r bs) : False := by
  rcases hself with ⟨u, n, hG⟩ | ⟨bs, hG⟩
  · cases h with
    | dormant hd _ =>
      exact RecGlobalType.not_dormant_of_involved
        (RecGlobalType.involved_of_msg_left hG) hd
    | send h1 hq =>
      rw [hG] at h1
      simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h1
      exact hq h1.2.1.symm
    | recv h1 hp =>
      rw [hG] at h1
      simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h1
      exact hp h1.1.symm
    | silentMsg h1 hrp =>
      rw [hG] at h1
      simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h1
      exact hrp h1.1
    | select h1 => rw [hG] at h1; cases h1
    | branch h1 => rw [hG] at h1; cases h1
    | silentChoice h1 => rw [hG] at h1; cases h1
  · cases h with
    | dormant hd _ =>
      exact RecGlobalType.not_dormant_of_involved
        (RecGlobalType.involved_of_choice_left hG) hd
    | select h1 hq =>
      rw [hG] at h1
      simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h1
      exact hq h1.2.1.symm
    | branch h1 hp =>
      rw [hG] at h1
      simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h1
      exact hp h1.1.symm
    | silentChoice h1 hrp =>
      rw [hG] at h1
      simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h1
      exact hrp h1.1
    | send h1 => rw [hG] at h1; cases h1
    | recv h1 => rw [hG] at h1; cases h1
    | silentMsg h1 => rw [hG] at h1; cases h1

/-- A projection layer at `G` with a relation closed under projection layers gives a
projection. -/
private theorem RecGlobalType.projects_of_projLeaf {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecLocalType P S L → Prop} {r : P}
    (hR : ∀ A B, R A B → RecGlobalType.ProjLeaf R r A B) {G : RecGlobalType P S L}
    {T : RecLocalType P S L} (h : RecGlobalType.ProjLeaf R r G T) :
    RecGlobalType.Projects r G T := by
  refine ⟨fun A B => R A B ∨ (A = G ∧ B = T), Or.inr ⟨rfl, rfl⟩, fun A B hAB => ?_⟩
  rcases hAB with hAB | ⟨rfl, rfl⟩
  · exact RecGlobalType.ProjLeaf.mono' (fun _ _ h => Or.inl h) (hR A B hAB)
  · exact RecGlobalType.ProjLeaf.mono' (fun _ _ h => Or.inl h) h

/-- Two projection layers of one global type have matching local heads, with continuations
related through a common global continuation. -/
private theorem RecGlobalType.projLeaf_headMatch {P S L : Type} [DecidableEq L]
    {R R' : RecGlobalType P S L → RecLocalType P S L → Prop} {r : P} {G : RecGlobalType P S L}
    {T : RecLocalType P S L} (h : RecGlobalType.ProjLeaf R r G T) :
    ∀ {T' : RecLocalType P S L}, RecGlobalType.ProjLeaf R' r G T' →
      RecType.HeadMatch (fun A B => ∃ G', R G' A ∧ R' G' B) T.hnf T'.hnf := by
  induction h with
  | dormant hd hT =>
    intro T' h'
    rw [hT, RecGlobalType.ProjLeaf.inv_dormant' h' hd]
    exact .done
  | send h1 hq hT hR =>
    intro T' h'
    obtain ⟨T2, hT2, hR2⟩ := RecGlobalType.ProjLeaf.inv_send' h' h1 hq
    rw [hT, hT2]
    exact .act ⟨_, hR, hR2⟩
  | recv h1 hp hT hR =>
    intro T' h'
    obtain ⟨T2, hT2, hR2⟩ := RecGlobalType.ProjLeaf.inv_recv' h' h1 hp
    rw [hT, hT2]
    exact .act ⟨_, hR, hR2⟩
  | select h1 hq hT hl hc =>
    intro T' h'
    obtain ⟨ts', hT2, hl2, hc2⟩ := RecGlobalType.ProjLeaf.inv_select' h' h1 hq
    rw [hT, hT2]
    refine .choice (fun l => (hl l).symm.trans (hl2 l)) fun l A B hA hB => ?_
    obtain ⟨G_l, hG_l⟩ := (RecGlobalType.Branches.mem_labels_iff _ l).1
      ((hl l).2 ((RecLocalType.Branches.mem_labels_iff _ l).2 ⟨A, hA⟩))
    exact ⟨G_l, hc l G_l A hG_l hA, hc2 l G_l B hG_l hB⟩
  | branch h1 hp hT hl hc =>
    intro T' h'
    obtain ⟨ts', hT2, hl2, hc2⟩ := RecGlobalType.ProjLeaf.inv_branch' h' h1 hp
    rw [hT, hT2]
    refine .choice (fun l => (hl l).symm.trans (hl2 l)) fun l A B hA hB => ?_
    obtain ⟨G_l, hG_l⟩ := (RecGlobalType.Branches.mem_labels_iff _ l).1
      ((hl l).2 ((RecLocalType.Branches.mem_labels_iff _ l).2 ⟨A, hA⟩))
    exact ⟨G_l, hc l G_l A hG_l hA, hc2 l G_l B hG_l hB⟩
  | silentMsg h1 hp hq hnd _ ih =>
    intro T' h'
    rcases RecGlobalType.ProjLeaf.inv_silentMsg' h' h1 hp hq with ⟨hd, -⟩ | ⟨-, h2⟩
    · exact absurd hd hnd
    · exact ih h2
  | silentChoice h1 hp hq hnd hne _ ih =>
    intro T' h'
    rcases RecGlobalType.ProjLeaf.inv_silentChoice' h' h1 hp hq with ⟨hd, -⟩ | ⟨-, -, h2⟩
    · exact absurd hd hnd
    · obtain ⟨l, v, hv⟩ := RecGlobalType.Branches.exists_lookup_of_ne_nil hne
      have hm := RecGlobalType.Branches.mem_entries_of_lookup _ l v hv
      exact ih l v hm (h2 l v hm)

/-- Uniqueness of projections up to regular-tree equality. -/
private theorem RecGlobalType.projects_unique' {P S L : Type} [DecidableEq L] {r : P}
    {G : RecGlobalType P S L} {T T' : RecLocalType P S L} (h : RecGlobalType.Projects r G T)
    (h' : RecGlobalType.Projects r G T') : T.TreeEq T' := by
  obtain ⟨R, hRG, hR⟩ := h
  obtain ⟨R', hRG', hR'⟩ := h'
  exact RecType.TreeEq.coind (R := fun A B => ∃ G', R G' A ∧ R' G' B)
    (fun A B ⟨G', hA, hB⟩ => RecGlobalType.projLeaf_headMatch (hR G' A hA) (hR' G' B hB))
    ⟨G, hRG, hRG'⟩

/-- Projections are closed under regular-tree equality of local types. -/
private theorem RecGlobalType.projects_treeEq_right' {P S L : Type} [DecidableEq L] {r : P}
    {G : RecGlobalType P S L} {T T' : RecLocalType P S L} (hT : T.TreeEq T')
    (h : RecGlobalType.Projects r G T) : RecGlobalType.Projects r G T' := by
  obtain ⟨R, hRG, hR⟩ := h
  refine ⟨fun A B => ∃ C, R A C ∧ C.TreeEq B, ⟨T, hRG, hT⟩, ?_⟩
  rintro A B ⟨C, hAC, hCB⟩
  have key : ∀ (A : RecGlobalType P S L) (C : RecLocalType P S L),
      RecGlobalType.ProjLeaf R r A C → ∀ B, C.TreeEq B →
        RecGlobalType.ProjLeaf (fun A B => ∃ C, R A C ∧ C.TreeEq B) r A B := by
    intro A C hl
    induction hl with
    | dormant hd hC => exact fun B hB => .dormant hd (RecLocalType.treeEq_end hB hC)
    | send h1 hq hC hR1 =>
      intro B hB
      obtain ⟨B1, hB1, hs⟩ := RecLocalType.treeEq_send hB hC
      exact .send h1 hq hB1 ⟨_, hR1, hs⟩
    | recv h1 hp hC hR1 =>
      intro B hB
      obtain ⟨B1, hB1, hs⟩ := RecLocalType.treeEq_recv hB hC
      exact .recv h1 hp hB1 ⟨_, hR1, hs⟩
    | select h1 hq hC hl hc =>
      intro B hB
      obtain ⟨ts', hB1, hl2, hc2⟩ := RecLocalType.treeEq_select hB hC
      refine .select h1 hq hB1 (fun l => (hl l).trans (hl2 l)) fun l G_l B_l hG hB_l => ?_
      obtain ⟨C_l, hC_l⟩ := (RecLocalType.Branches.mem_labels_iff _ l).1
        ((hl l).1 ((RecGlobalType.Branches.mem_labels_iff _ l).2 ⟨G_l, hG⟩))
      exact ⟨C_l, hc l G_l C_l hG hC_l, hc2 l C_l B_l hC_l hB_l⟩
    | branch h1 hp hC hl hc =>
      intro B hB
      obtain ⟨ts', hB1, hl2, hc2⟩ := RecLocalType.treeEq_branch hB hC
      refine .branch h1 hp hB1 (fun l => (hl l).trans (hl2 l)) fun l G_l B_l hG hB_l => ?_
      obtain ⟨C_l, hC_l⟩ := (RecLocalType.Branches.mem_labels_iff _ l).1
        ((hl l).1 ((RecGlobalType.Branches.mem_labels_iff _ l).2 ⟨G_l, hG⟩))
      exact ⟨C_l, hc l G_l C_l hG hC_l, hc2 l C_l B_l hC_l hB_l⟩
    | silentMsg h1 hp hq hnd _ ih => exact fun B hB => .silentMsg h1 hp hq hnd (ih B hB)
    | silentChoice h1 hp hq hnd hne _ ih =>
      exact fun B hB => .silentChoice h1 hp hq hnd hne fun l G_l hm => ih l G_l hm B hB
  exact key A C (hR A C hAC) B hCB

/-- Involvement is invariant under regular-tree equality. -/
private theorem RecGlobalType.involved_of_treeEq {P S L : Type} [DecidableEq L] {r : P}
    {A A' : RecGlobalType P S L} (h : A.TreeEq A') (hi : A.Involved r) : A'.Involved r :=
  RecGlobalType.headInv_of_treeEq h hi

/-- Dormancy is invariant under regular-tree equality. -/
private theorem RecGlobalType.dormant_of_treeEq {P S L : Type} [DecidableEq L] {r : P}
    {A A' : RecGlobalType P S L} (h : A.TreeEq A') (hd : A.Dormant r) : A'.Dormant r := by
  rintro ⟨X', hX', hi⟩
  obtain ⟨X, hX, hs⟩ := RecGlobalType.canReach_of_treeEq (RecType.TreeEq.symm h) hX'
  exact hd ⟨X, hX, RecGlobalType.involved_of_treeEq hs hi⟩

/-- Projections are invariant under regular-tree equality of label-valid global types. -/
private theorem RecGlobalType.projects_of_treeEq' {P S L : Type} [DecidableEq L] {r : P}
    {G G' : RecGlobalType P S L} {T : RecLocalType P S L} (hl' : G'.LabelsValid)
    (hG : G.TreeEq G') (h : RecGlobalType.Projects r G T) : RecGlobalType.Projects r G' T := by
  obtain ⟨R, hRG, hR⟩ := h
  let R' : RecGlobalType P S L → RecLocalType P S L → Prop :=
    fun A' B => ∃ A, A.TreeEq A' ∧ R A B ∧ A'.LabelsValid
  refine ⟨R', ⟨G, hG, hRG, hl'⟩, ?_⟩
  rintro A' B ⟨A, hAA, hAB, hlA⟩
  have key : ∀ (A : RecGlobalType P S L) (B : RecLocalType P S L),
      RecGlobalType.ProjLeaf R r A B → ∀ A', A.TreeEq A' → A'.LabelsValid →
        RecGlobalType.ProjLeaf R' r A' B := by
    intro A B hl
    induction hl with
    | dormant hd hB => exact fun A' hA _ => .dormant (RecGlobalType.dormant_of_treeEq hA hd) hB
    | send h1 hq hB hR1 =>
      intro A' hA hlA
      obtain ⟨A1, he, hs⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hA
        (RecType.ObsEdge.act h1)
      exact .send (RecGlobalType.obsEdge_msg_inv he) hq hB
        ⟨_, hs, hR1, RecGlobalType.labelsValid_obsEdge hlA he⟩
    | recv h1 hp hB hR1 =>
      intro A' hA hlA
      obtain ⟨A1, he, hs⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hA
        (RecType.ObsEdge.act h1)
      exact .recv (RecGlobalType.obsEdge_msg_inv he) hp hB
        ⟨_, hs, hR1, RecGlobalType.labelsValid_obsEdge hlA he⟩
    | @select A0 B0 q bs ts h1 hq hB hl hc =>
      intro A' hA hlA
      obtain ⟨_, he, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hA
        (RecType.ObsEdge.choiceHead h1)
      obtain ⟨bs', h1'⟩ := RecGlobalType.obsEdge_choiceHead_inv he
      have hlab : ∀ l, l ∈ bs.labels ↔ l ∈ bs'.labels := by
        intro l
        rw [RecGlobalType.Branches.mem_labels_iff, RecGlobalType.Branches.mem_labels_iff]
        constructor
        · rintro ⟨v, hv⟩
          obtain ⟨_, he, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hA
            (RecType.ObsEdge.choice h1 hv)
          obtain ⟨bs'', h2, h3⟩ := RecGlobalType.obsEdge_choice_inv he
          rw [h1'] at h2
          cases h2
          exact ⟨_, h3⟩
        · rintro ⟨v, hv⟩
          obtain ⟨_, he, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd hA
            (RecType.ObsEdge.choice h1' hv)
          obtain ⟨bs'', h2, h3⟩ := RecGlobalType.obsEdge_choice_inv he
          rw [h1] at h2
          cases h2
          exact ⟨_, h3⟩
      refine .select h1' hq hB (fun l => (hlab l).symm.trans (hl l)) fun l G_l T_l hG hT => ?_
      obtain ⟨A_l, he, hs⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd hA
        (RecType.ObsEdge.choice h1' hG)
      obtain ⟨bs'', h2, h3⟩ := RecGlobalType.obsEdge_choice_inv he
      rw [h1] at h2
      cases h2
      exact ⟨A_l, hs, hc l A_l T_l h3 hT,
        RecGlobalType.labelsValid_obsEdge hlA (RecType.ObsEdge.choice h1' hG)⟩
    | @branch A0 B0 p bs ts h1 hp hB hl hc =>
      intro A' hA hlA
      obtain ⟨_, he, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hA
        (RecType.ObsEdge.choiceHead h1)
      obtain ⟨bs', h1'⟩ := RecGlobalType.obsEdge_choiceHead_inv he
      have hlab : ∀ l, l ∈ bs.labels ↔ l ∈ bs'.labels := by
        intro l
        rw [RecGlobalType.Branches.mem_labels_iff, RecGlobalType.Branches.mem_labels_iff]
        constructor
        · rintro ⟨v, hv⟩
          obtain ⟨_, he, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hA
            (RecType.ObsEdge.choice h1 hv)
          obtain ⟨bs'', h2, h3⟩ := RecGlobalType.obsEdge_choice_inv he
          rw [h1'] at h2
          cases h2
          exact ⟨_, h3⟩
        · rintro ⟨v, hv⟩
          obtain ⟨_, he, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd hA
            (RecType.ObsEdge.choice h1' hv)
          obtain ⟨bs'', h2, h3⟩ := RecGlobalType.obsEdge_choice_inv he
          rw [h1] at h2
          cases h2
          exact ⟨_, h3⟩
      refine .branch h1' hp hB (fun l => (hlab l).symm.trans (hl l)) fun l G_l T_l hG hT => ?_
      obtain ⟨A_l, he, hs⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd hA
        (RecType.ObsEdge.choice h1' hG)
      obtain ⟨bs'', h2, h3⟩ := RecGlobalType.obsEdge_choice_inv he
      rw [h1] at h2
      cases h2
      exact ⟨A_l, hs, hc l A_l T_l h3 hT,
        RecGlobalType.labelsValid_obsEdge hlA (RecType.ObsEdge.choice h1' hG)⟩
    | silentMsg h1 hp hq hnd _ ih =>
      intro A' hA hlA
      obtain ⟨A1, he, hs⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hA
        (RecType.ObsEdge.act h1)
      exact .silentMsg (RecGlobalType.obsEdge_msg_inv he) hp hq
        (fun hd => hnd (RecGlobalType.dormant_of_treeEq (RecType.TreeEq.symm hA) hd))
        (ih A1 hs (RecGlobalType.labelsValid_obsEdge hlA he))
    | silentChoice h1 hp hq hnd hne _ ih =>
      intro A' hA hlA
      obtain ⟨_, he, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hA
        (RecType.ObsEdge.choiceHead h1)
      obtain ⟨bs', h1'⟩ := RecGlobalType.obsEdge_choiceHead_inv he
      have hlv := RecGlobalType.labelsValid_hnf hlA
      rw [h1'] at hlv
      refine .silentChoice h1' hp hq
        (fun hd => hnd (RecGlobalType.dormant_of_treeEq (RecType.TreeEq.symm hA) hd))
        ?_ fun l A_l' hm => ?_
      · obtain ⟨l, v, hv⟩ := RecGlobalType.Branches.exists_lookup_of_ne_nil hne
        obtain ⟨_, he, -⟩ := _root_.Cslib.LTS.Bisimilarity.follow_fst hA
          (RecType.ObsEdge.choice h1 hv)
        obtain ⟨bs'', h2, h3⟩ := RecGlobalType.obsEdge_choice_inv he
        rw [h1'] at h2
        cases h2
        rintro rfl
        simp [RecType.Branches.lookup] at h3
      · have hv : bs'.lookup l = some A_l' := by
          cases hlv with
          | choice _ hb => exact RecGlobalType.Branches.lookup_of_mem_entries _ _ _ hb hm
        obtain ⟨A_l, he, hs⟩ := _root_.Cslib.LTS.Bisimilarity.follow_snd hA
          (RecType.ObsEdge.choice h1' hv)
        obtain ⟨bs'', h2, h3⟩ := RecGlobalType.obsEdge_choice_inv he
        rw [h1] at h2
        cases h2
        exact ih l A_l (RecGlobalType.Branches.mem_entries_of_lookup _ _ _ h3) A_l' hs
          (RecGlobalType.labelsValid_obsEdge hlA (RecType.ObsEdge.choice h1' hv))
  exact key A B (hR A B hAB) A' hAA hlA

/-- Every continuation reachable from a projected global type is dormant or has a projection
layer for the projection's relation. -/
private theorem RecGlobalType.covered {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecLocalType P S L → Prop} {r : P}
    (hR : ∀ A B, R A B → RecGlobalType.ProjLeaf R r A B) {G : RecGlobalType P S L}
    {T : RecLocalType P S L} (h : RecGlobalType.ProjLeaf R r G T) {G' : RecGlobalType P S L}
    (hr : RecGlobalType.obsLTS.CanReach G G') :
    G'.Dormant r ∨ ∃ T', RecGlobalType.ProjLeaf R r G' T' := by
  refine RecGlobalType.canReach_induction
    (fun A => A.Dormant r ∨ ∃ T', RecGlobalType.ProjLeaf R r A T') (Or.inr ⟨T, h⟩)
    (fun A B _ hA hAB => ?_) hr
  rcases hA with hd | ⟨TA, hA⟩
  · exact Or.inl (RecGlobalType.Dormant.succ hd hAB)
  · clear h
    induction hA with
    | dormant hd _ => exact Or.inl (RecGlobalType.Dormant.succ hd hAB)
    | @send A0 A1 _ _ q u h1 _ _ hR1 =>
      rcases hAB with ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs, _⟩ <;> rw [h1] at hs
      · simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at hs
        obtain ⟨-, -, -, rfl⟩ := hs
        exact Or.inr ⟨_, hR _ _ hR1⟩
      · cases hs
    | @recv A0 A1 _ _ p u h1 _ _ hR1 =>
      rcases hAB with ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs, _⟩ <;> rw [h1] at hs
      · simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at hs
        obtain ⟨-, -, -, rfl⟩ := hs
        exact Or.inr ⟨_, hR _ _ hR1⟩
      · cases hs
    | select h1 _ _ hl hc =>
      rcases hAB with ⟨_, _, _, hs⟩ | ⟨_, _, bs', l, hs, hv⟩ <;> rw [h1] at hs
      · cases hs
      · simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at hs
        obtain ⟨-, -, rfl⟩ := hs
        obtain ⟨T_l, hT_l⟩ := (RecLocalType.Branches.mem_labels_iff _ l).1
          ((hl l).1 ((RecGlobalType.Branches.mem_labels_iff _ l).2 ⟨_, hv⟩))
        exact Or.inr ⟨_, hR _ _ (hc l _ T_l hv hT_l)⟩
    | branch h1 _ _ hl hc =>
      rcases hAB with ⟨_, _, _, hs⟩ | ⟨_, _, bs', l, hs, hv⟩ <;> rw [h1] at hs
      · cases hs
      · simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at hs
        obtain ⟨-, -, rfl⟩ := hs
        obtain ⟨T_l, hT_l⟩ := (RecLocalType.Branches.mem_labels_iff _ l).1
          ((hl l).1 ((RecGlobalType.Branches.mem_labels_iff _ l).2 ⟨_, hv⟩))
        exact Or.inr ⟨_, hR _ _ (hc l _ T_l hv hT_l)⟩
    | silentMsg h1 _ _ _ hpl =>
      rcases hAB with ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs, _⟩ <;> rw [h1] at hs
      · simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at hs
        obtain ⟨-, -, -, rfl⟩ := hs
        exact Or.inr ⟨_, hpl⟩
      · cases hs
    | silentChoice h1 _ _ _ _ hall =>
      rcases hAB with ⟨_, _, _, hs⟩ | ⟨_, _, bs', l, hs, hv⟩ <;> rw [h1] at hs
      · cases hs
      · simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at hs
        obtain ⟨-, -, rfl⟩ := hs
        exact Or.inr ⟨_, hall l B (RecGlobalType.Branches.mem_entries_of_lookup _ _ _ hv)⟩

/-- A projectable type has no reachable principal self-interaction of the role. -/
private theorem RecGlobalType.not_projectable_of_self' {P S L : Type} [DecidableEq L] {r : P}
    {G G' : RecGlobalType P S L} (hreach : RecGlobalType.obsLTS.CanReach G G')
    (hself : (∃ u next, G'.hnf = .msg r r u next) ∨ ∃ bs, G'.hnf = RecGlobalType.choice r r bs) :
    ¬ RecGlobalType.Projectable r G := by
  rintro ⟨T, R, hRG, hR⟩
  have hinv : G'.Involved r := by
    rcases hself with ⟨u, n, h⟩ | ⟨bs, h⟩
    · exact RecGlobalType.involved_of_msg_left h
    · exact RecGlobalType.involved_of_choice_left h
  rcases RecGlobalType.covered hR (hR G T hRG) hreach with hd | ⟨T', hpl⟩
  · exact RecGlobalType.not_dormant_of_involved hinv hd
  · exact RecGlobalType.ProjLeaf.not_self' hpl hself

/-- A projection layer admits no infinite path of silent continuations at which the role is
not dormant. -/
private theorem RecGlobalType.ProjLeaf.no_silent_path {P S L : Type} [DecidableEq L]
    {R : RecGlobalType P S L → RecLocalType P S L → Prop} {r : P} {G : RecGlobalType P S L}
    {T : RecLocalType P S L} (h : RecGlobalType.ProjLeaf R r G T) :
    ¬ ∃ f : Nat → RecGlobalType P S L, f 0 = G ∧
      ∀ n, ¬ (f n).Dormant r ∧ RecGlobalType.SilentStep r (f n) (f (n + 1)) := by
  induction h with
  | dormant hd _ =>
    rintro ⟨f, rfl, hf⟩
    exact (hf 0).1 hd
  | send h1 =>
    rintro ⟨f, rfl, hf⟩
    rcases (hf 0).2 with ⟨h2, hp, _⟩ | ⟨h2, _, _, _⟩ <;> rw [h1] at h2
    · simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h2
      exact hp h2.1
    · cases h2
  | recv h1 =>
    rintro ⟨f, rfl, hf⟩
    rcases (hf 0).2 with ⟨h2, _, hq⟩ | ⟨h2, _, _, _⟩ <;> rw [h1] at h2
    · simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h2
      exact hq h2.2.1
    · cases h2
  | select h1 =>
    rintro ⟨f, rfl, hf⟩
    rcases (hf 0).2 with ⟨h2, _, _⟩ | ⟨h2, hp, _, _⟩ <;> rw [h1] at h2
    · cases h2
    · simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h2
      exact hp h2.1
  | branch h1 =>
    rintro ⟨f, rfl, hf⟩
    rcases (hf 0).2 with ⟨h2, _, _⟩ | ⟨h2, _, hq, _⟩ <;> rw [h1] at h2
    · cases h2
    · simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h2
      exact hq h2.2.1
  | silentMsg h1 _ _ _ _ ih =>
    rintro ⟨f, rfl, hf⟩
    rcases (hf 0).2 with ⟨h2, _, _⟩ | ⟨h2, _, _, _⟩ <;> rw [h1] at h2
    · simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at h2
      obtain ⟨-, -, -, h3⟩ := h2
      exact ih ⟨fun n => f (n + 1), h3.symm, fun n => hf (n + 1)⟩
    · cases h2
  | silentChoice h1 _ _ _ _ _ ih =>
    rintro ⟨f, rfl, hf⟩
    rcases (hf 0).2 with ⟨h2, _, _⟩ | ⟨h2, _, _, hv⟩ <;> rw [h1] at h2
    · cases h2
    · simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h2
      obtain ⟨-, -, rfl⟩ := h2
      exact ih _ _ (RecGlobalType.Branches.mem_entries_of_lookup _ _ _ hv)
        ⟨fun n => f (n + 1), rfl, fun n => hf (n + 1)⟩

/-- A projectable type is role-locally productive. -/
private theorem RecGlobalType.productive_of_projects {P S L : Type} [DecidableEq L] {r : P}
    {G : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.Projects r G T) :
    G.Productive r := by
  obtain ⟨R, hRG, hR⟩ := h
  intro G' hG' hnd
  rcases RecGlobalType.covered hR (hR G T hRG) hG' with hd | ⟨T', hpl⟩
  · exact absurd hd hnd
  · exact hpl.no_silent_path

/-- Projections continue along a message silent for the role. -/
private theorem RecGlobalType.projects_silentMsg' {P S L : Type} [DecidableEq L] {r p q : P}
    {u : S} {G G' : RecGlobalType P S L} {T : RecLocalType P S L}
    (h : RecGlobalType.Projects r G T) (hG : G.hnf = .msg p q u G') (hp : r ≠ p) (hq : r ≠ q) :
    RecGlobalType.Projects r G' T := by
  obtain ⟨R, hRG, hR⟩ := h
  rcases RecGlobalType.ProjLeaf.inv_silentMsg' (hR G T hRG) hG hp hq with ⟨hd, hT⟩ | ⟨-, h2⟩
  · exact RecGlobalType.projects_of_projLeaf hR
      (.dormant (RecGlobalType.Dormant.succ hd (Or.inl ⟨_, _, _, hG⟩)) hT)
  · exact RecGlobalType.projects_of_projLeaf hR h2

/-- Projections continue along every branch of a choice silent for the role. -/
private theorem RecGlobalType.projects_silentChoice' {P S L : Type} [DecidableEq L]
    {r p q : P} {G G_l : RecGlobalType P S L} {bs : RecGlobalType.Branches P S L} {l : L}
    {T : RecLocalType P S L} (h : RecGlobalType.Projects r G T) (hG : G.hnf =
        RecGlobalType.choice p q bs)
    (hp : r ≠ p) (hq : r ≠ q) (hl : bs.lookup l = some G_l) : RecGlobalType.Projects r G_l T := by
  obtain ⟨R, hRG, hR⟩ := h
  rcases RecGlobalType.ProjLeaf.inv_silentChoice' (hR G T hRG) hG hp hq with ⟨hd, hT⟩ |
    ⟨-, -, h2⟩
  · exact RecGlobalType.projects_of_projLeaf hR
      (.dormant (RecGlobalType.Dormant.succ hd (Or.inr ⟨_, _, _, _, hG, hl⟩)) hT)
  · exact RecGlobalType.projects_of_projLeaf hR
      (h2 l G_l (RecGlobalType.Branches.mem_entries_of_lookup _ _ _ hl))

/-- Every continuation reachable from a projected type is projected. -/
private theorem RecGlobalType.projects_canReach {P S L : Type} [DecidableEq L] {r : P}
    {G G' : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.Projects r G T)
    (hr : RecGlobalType.obsLTS.CanReach G G') : ∃ T', RecGlobalType.Projects r G' T' := by
  obtain ⟨R, hRG, hR⟩ := h
  rcases RecGlobalType.covered hR (hR G T hRG) hr with hd | ⟨T', hpl⟩
  · exact ⟨.end, RecGlobalType.projects_of_projLeaf hR (.dormant hd rfl)⟩
  · exact ⟨T', RecGlobalType.projects_of_projLeaf hR hpl⟩

/-- `dormantB` decides dormancy on closed guarded types. -/
theorem RecGlobalType.dormantB_iff {P S L : Type} [DecidableEq P] [DecidableEq L]
    {G : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded) (r : P) :
    G.dormantB r = true ↔ G.Dormant r := by
  unfold RecGlobalType.dormantB
  rw [RecGlobalType.Graph.dormant_iff ⟨hc, hg⟩ (RecGlobalType.resolve_adequate hc hg) r]
  simp

/-- Silent nodes: the head is a message or choice in which `r` is neither sender nor receiver. -/
private theorem RecGlobalType.Graph.silentB_iff {P S L : Type} [DecidableEq P]
    {graph : RecGlobalType.Graph P S L} {r : P} {x : Fin graph.size} :
    graph.silentB r x = true ↔ (∃ p q u n, graph.head x = some (.msg p q u n) ∧ r ≠ p ∧ r ≠ q) ∨
      ∃ p q ts, graph.head x = some (RecGlobalType.Node.choice p q ts) ∧ r ≠ p ∧ r ≠ q := by
  unfold RecGlobalType.Graph.silentB
  cases h : graph.head x with
  | none => simp
  | some node =>
    cases node with
    | «end» => simp
    | act hd' n => obtain ⟨p, q, u⟩ := hd'; simp
    | choice hd' ts => obtain ⟨p, q⟩ := hd'; simp
    | «alias» t => simp

/-- Successors along role-silent edges between nodes at which `r` is not dormant. -/
private theorem RecGlobalType.Graph.mem_silentSuccs {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {x y : Fin graph.size} :
    y ∈ graph.silentSuccs r active x ↔
      (x ∈ active ∧ graph.silentB r x = true) ∧ y ∈ graph.succs x ∧ y ∈ active := by
  unfold RecGlobalType.Graph.silentSuccs RecGlobalType.Graph.activeSilentB
  split
  · rename_i h
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    simp [h]
  · rename_i h
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    simp only [List.not_mem_nil, false_iff]
    exact fun ⟨h1, _⟩ => h h1

/-- A reachability path from `w` to `x` is empty or starts with a successor of `w`. -/
private theorem RecGlobalType.Graph.Reach.cases_single {P S L : Type}
    {graph : RecGlobalType.Graph P S L} {next : Fin graph.size → List (Fin graph.size)}
    {w x : Fin graph.size} (h : RecGlobalType.Graph.Reach next [w] x) :
    x = w ∨ RecGlobalType.Graph.Reach next (next w) x := by
  induction h with
  | base hx => exact Or.inl (List.mem_singleton.1 hx)
  | step _ hy ih =>
    rcases ih with rfl | ih
    · exact Or.inr (.base hy)
    · exact Or.inr (.step ih hy)

/-- The silent-cycle check, as a statement on reachability. -/
private theorem RecGlobalType.Graph.productiveB_spec {P S L : Type} [DecidableEq P]
    [DecidableEq L] (graph : RecGlobalType.Graph P S L) (r : P) :
    graph.productiveB r = true ↔ ∀ x, RecGlobalType.Graph.Reach graph.succs [graph.root] x →
      x ∈ graph.activeNodes r → graph.silentB r x = true →
        ¬ RecGlobalType.Graph.Reach (graph.silentSuccs r (graph.activeNodes r))
          (graph.silentSuccs r (graph.activeNodes r) x) x := by
  simp only [RecGlobalType.Graph.productiveB, RecGlobalType.Graph.activeSilentB]
  constructor
  · intro h x hx ha hs hr
    have hx' := List.all_eq_true.1 h x ((RecGlobalType.Graph.mem_reachFrom _ _ _ _).2 hx)
    rw [List.contains_iff_mem.2 ha, hs, List.contains_iff_mem.2
      ((RecGlobalType.Graph.mem_reachFrom _ _ _ _).2 hr)] at hx'
    simp at hx'
  · intro h
    refine List.all_eq_true.2 fun x hx => ?_
    have hx' := (RecGlobalType.Graph.mem_reachFrom _ _ _ _).1 hx
    by_cases ha : x ∈ graph.activeNodes r
    · by_cases hs : graph.silentB r x = true
      · have hn := h x hx' ha hs
        have hc : (graph.reachFrom (graph.silentSuccs r (graph.activeNodes r))
            (graph.silentSuccs r (graph.activeNodes r) x)).contains x = false := by
          rw [Bool.eq_false_iff]
          intro hc
          exact hn ((RecGlobalType.Graph.mem_reachFrom _ _ _ _).1 (List.contains_iff_mem.1 hc))
        rw [hc]
        simp
      · rw [Bool.not_eq_true] at hs
        rw [hs]
        simp
    · have hc : (graph.activeNodes r).contains x = false := by simpa using ha
      rw [hc]
      simp

/-- A silent node bisimilar to a closed guarded type turns continuation steps into silent
steps. -/
private theorem RecGlobalType.Graph.silentStep_of_sim {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {G G' : RecGlobalType P S L}
    {x : Fin graph.size} (hc : G.Closed) (hg : G.Guarded) (h : graph.Sim G x)
    (hs : graph.silentB r x = true) (hsucc : RecGlobalType.Succ G G') :
    RecGlobalType.SilentStep r G G' := by
  rcases RecGlobalType.Graph.silentB_iff.1 hs with ⟨p, q, u, n, hx, hp, hq⟩ |
    ⟨p, q, ts, hx, hp, hq⟩ <;>
  rcases RecGlobalType.Graph.sim_head hc hg h with ⟨h1, h2⟩ |
    ⟨p', q', u', n', x', h1, h2, -⟩ | ⟨p', q', bs, ts', h1, h2, -⟩ <;> rw [hx] at h2 <;>
    simp only [Option.some.injEq, reduceCtorEq, RecType.Node.act.injEq,
      RecType.Node.choice.injEq, Prod.mk.injEq, and_assoc] at h2
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
    rcases hsucc with ⟨_, _, _, hs'⟩ | ⟨_, _, _, _, hs', _⟩ <;> rw [h1] at hs'
    · simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at hs'
      obtain ⟨-, -, -, rfl⟩ := hs'
      exact .msg h1 hp hq
    · cases hs'
  · obtain ⟨rfl, rfl, rfl⟩ := h2
    rcases hsucc with ⟨_, _, _, hs'⟩ | ⟨_, _, _, l, hs', hv⟩ <;> rw [h1] at hs'
    · cases hs'
    · simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at hs'
      obtain ⟨-, -, rfl⟩ := hs'
      exact .choice h1 hp hq hv

/-- `productiveB` decides role-local productivity on closed guarded types. -/
theorem RecGlobalType.productiveB_iff {P S L : Type} [DecidableEq P] [DecidableEq L]
    {G : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded) (r : P) :
    G.productiveB r = true ↔ G.Productive r := by
  have hs0 := RecGlobalType.resolve_adequate hc hg
  have hG : G.Good := ⟨hc, hg⟩
  unfold RecGlobalType.productiveB
  rw [RecGlobalType.Graph.productiveB_spec]
  constructor
  · intro hp G' hG' hnd ⟨f, hf0, hf⟩
    obtain ⟨x0, hx0, hs⟩ := RecGlobalType.Graph.sim_canReach hG hs0 hG'
    have hreach : ∀ n, RecGlobalType.obsLTS.CanReach G (f n) := by
      intro n
      induction n with
      | zero => exact hf0 ▸ hG'
      | succ n ih =>
        refine RecGlobalType.canReach_succ ih ?_
        rcases (hf n).2 with ⟨h1, _, _⟩ | ⟨h1, _, _, h2⟩
        · exact Or.inl ⟨_, _, _, h1⟩
        · exact Or.inr ⟨_, _, _, _, h1, h2⟩
    have step : ∀ n (x : Fin G.resolve.size), (RecGlobalType.Graph.Sim G.resolve) (f n) x →
        ∃ x', x' ∈
            RecGlobalType.Graph.silentSuccs G.resolve r (RecGlobalType.Graph.activeNodes G.resolve
                r) x ∧
          (RecGlobalType.Graph.Sim G.resolve) (f (n + 1)) x' := by
      intro n x hx
      have hgood := RecGlobalType.Good.canReach hG (hreach n)
      have hsucc : RecGlobalType.Succ (f n) (f (n + 1)) := by
        rcases (hf n).2 with ⟨h1, _, _⟩ | ⟨h1, _, _, h2⟩
        · exact Or.inl ⟨_, _, _, h1⟩
        · exact Or.inr ⟨_, _, _, _, h1, h2⟩
      obtain ⟨x', hx', hs'⟩ := RecGlobalType.Graph.sim_succ hgood.1 hgood.2 hx hsucc
      refine ⟨x', RecGlobalType.Graph.mem_silentSuccs.2 ⟨⟨?_, ?_⟩, hx', ?_⟩, hs'⟩
      · have := (RecGlobalType.Graph.dormant_iff hgood hx r).not.1 (hf n).1
        simpa using this
      · rcases (hf n).2 with ⟨h1, hp1, hq1⟩ | ⟨h1, hp1, hq1, _⟩ <;>
        rcases RecGlobalType.Graph.sim_head hgood.1 hgood.2 hx with ⟨h3, -⟩ |
          ⟨_, _, _, _, _, h3, h4, -⟩ | ⟨_, _, _, _, h3, h4, -⟩ <;> rw [h1] at h3 <;>
          simp only [reduceCtorEq, RecType.act.injEq,
            RecType.choice.injEq, Prod.mk.injEq, and_assoc] at h3
        · obtain ⟨rfl, rfl, -, -⟩ := h3
          exact RecGlobalType.Graph.silentB_iff.2 (Or.inl ⟨_, _, _, _, h4, hp1, hq1⟩)
        · obtain ⟨rfl, rfl, -⟩ := h3
          exact RecGlobalType.Graph.silentB_iff.2 (Or.inr ⟨_, _, _, h4, hp1, hq1⟩)
      · have hgood' := RecGlobalType.Good.canReach hG (hreach (n + 1))
        have := (RecGlobalType.Graph.dormant_iff hgood' hs' r).not.1 (hf (n + 1)).1
        simpa using this
    choose g hg' using step
    let s : (n : Nat) → {x : Fin G.resolve.size // (RecGlobalType.Graph.Sim G.resolve) (f n) x} :=
        fun n =>
      Nat.rec (motive :=
          fun n => {x : Fin G.resolve.size // (RecGlobalType.Graph.Sim G.resolve) (f n) x})
        ⟨x0, hf0 ▸ hs⟩ (fun n p => ⟨g n p.1 p.2, (hg' n p.1 p.2).2⟩) n
    have hsucc : ∀ n, (s (n + 1)).1 ∈
        RecGlobalType.Graph.silentSuccs G.resolve r (RecGlobalType.Graph.activeNodes G.resolve r)
            (s n).1 :=
      fun n => (hg' n (s n).1 (s n).2).1
    have hreach0 : ∀ n,
        RecGlobalType.Graph.Reach (RecGlobalType.Graph.succs G.resolve) [G.resolve.root] (s n).1 :=
            by
      intro n
      induction n with
      | zero =>
        exact RecGlobalType.Graph.Reach.trans (.base List.mem_cons_self) hx0
      | succ n ih => exact .step ih (RecGlobalType.Graph.mem_silentSuccs.1 (hsucc n)).2.1
    have hpath : ∀ i k, RecGlobalType.Graph.Reach
        (RecGlobalType.Graph.silentSuccs G.resolve r (RecGlobalType.Graph.activeNodes G.resolve r))
        (RecGlobalType.Graph.silentSuccs G.resolve r (RecGlobalType.Graph.activeNodes G.resolve r)
            (s i).1) (s (i + k + 1)).1 := by
      intro i k
      induction k with
      | zero => exact .base (hsucc i)
      | succ k ih => exact .step ih (hsucc (i + k + 1))
    have hninj : ¬ Function.Injective (fun n : Fin (G.resolve.size + 1) => (s n.val).1) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    obtain ⟨a, b, hab, heq⟩ : ∃ a b : Fin (G.resolve.size + 1), a ≠ b ∧
        (s a.val).1 = (s b.val).1 := by
      by_contra hne
      exact hninj fun a b h => by
        by_contra hab
        exact hne ⟨a, b, hab, h⟩
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
    · have hk := hpath a.val (b.val - a.val - 1)
      rw [show a.val + (b.val - a.val - 1) + 1 = b.val by omega] at hk
      have hsx := (RecGlobalType.Graph.mem_silentSuccs.1 (hsucc a.val)).1
      rw [← heq] at hk
      exact hp _ (hreach0 a.val) hsx.1 hsx.2 hk
    · have hk := hpath b.val (a.val - b.val - 1)
      rw [show b.val + (a.val - b.val - 1) + 1 = a.val by omega] at hk
      have hsx := (RecGlobalType.Graph.mem_silentSuccs.1 (hsucc b.val)).1
      rw [heq] at hk
      exact hp _ (hreach0 b.val) hsx.1 hsx.2 hk
  · intro hprod x hx ha hsl hcyc
    obtain ⟨G', hG', hs⟩ := RecGlobalType.Graph.sim_reach hs0 hx
    let C : Fin G.resolve.size → Prop := fun y =>
      RecGlobalType.Graph.Reach (RecGlobalType.Graph.silentSuccs G.resolve r
          (RecGlobalType.Graph.activeNodes G.resolve r)) [x] y ∧
        RecGlobalType.Graph.Reach (RecGlobalType.Graph.silentSuccs G.resolve r
            (RecGlobalType.Graph.activeNodes G.resolve r))
          (RecGlobalType.Graph.silentSuccs G.resolve r (RecGlobalType.Graph.activeNodes G.resolve
              r) y) x
    have hC0 : C x := ⟨.base List.mem_cons_self, hcyc⟩
    have hCstep : ∀ y, C y → ∃ y', y' ∈
        RecGlobalType.Graph.silentSuccs G.resolve r (RecGlobalType.Graph.activeNodes G.resolve r) y
            ∧
        C y' := by
      rintro y ⟨h1, h2⟩
      obtain ⟨w, hw, hwx⟩ := RecGlobalType.Graph.reach_iff_exists.1 h2
      refine ⟨w, hw, .step h1 hw, ?_⟩
      rcases RecGlobalType.Graph.Reach.cases_single hwx with rfl | h3
      · exact hcyc
      · exact h3
    have hstate : ∀ (p : RecGlobalType P S L × Fin G.resolve.size),
        ((RecGlobalType.Graph.Sim G.resolve) p.1 p.2 ∧ C p.2 ∧ p.1.Good) →
        ∃ p' : RecGlobalType P S L × Fin G.resolve.size,
          ((RecGlobalType.Graph.Sim G.resolve) p'.1 p'.2 ∧ C p'.2 ∧ p'.1.Good) ∧ ¬ p.1.Dormant r ∧
            RecGlobalType.SilentStep r p.1 p'.1 := by
      rintro ⟨t, y⟩ ⟨hty, hCy, hgt⟩
      obtain ⟨y', hy', hCy'⟩ := hCstep y hCy
      have hyy := RecGlobalType.Graph.mem_silentSuccs.1 hy'
      obtain ⟨t', htt, hst⟩ := RecGlobalType.Graph.sim_succ_rev hty hyy.2.1
      obtain ⟨obs, he⟩ := htt.obsEdge
      refine ⟨(t', y'), ⟨hst, hCy', RecGlobalType.Good.obsEdge hgt he⟩, ?_,
        RecGlobalType.Graph.silentStep_of_sim hgt.1 hgt.2 hty hyy.1.2 htt⟩
      have := (RecGlobalType.Graph.dormant_iff hgt hty r).not.2 (by simpa using hyy.1.1)
      exact this
    choose nxt hnxt using hstate
    let s : Nat → {p : RecGlobalType P S L × Fin G.resolve.size //
        (RecGlobalType.Graph.Sim G.resolve) p.1 p.2 ∧ C p.2 ∧ p.1.Good} := fun n =>
      Nat.rec ⟨(G', x), hs, hC0, RecGlobalType.Good.canReach hG hG'⟩
        (fun _ p => ⟨nxt p.1 p.2, (hnxt p.1 p.2).1⟩) n
    refine hprod G' hG' ?_ ⟨fun n => (s n).1.1, rfl, fun n => ?_⟩
    · exact (hnxt (s 0).1 (s 0).2).2.1
    · exact ⟨(hnxt (s n).1 (s n).2).2.1, (hnxt (s n).1 (s n).2).2.2⟩

mutual
/-- Closedness is monotone in the number of enclosing binders. -/
private theorem RecLocalType.closedAt_mono' {P S L : Type} :
    ∀ (G : RecLocalType P S L) (m n : Nat), m ≤ n → G.closedAt m = true →
      G.closedAt n = true
  | .end, _, _, _, _ => rfl
  | .send _ _ next, m, n, h, hc => RecLocalType.closedAt_mono' next m n h hc
  | .recv _ _ next, m, n, h, hc => RecLocalType.closedAt_mono' next m n h hc
  | .select _ branches, m, n, h, hc => RecLocalType.Branches.closedAt_mono' branches m n h hc
  | .branch _ branches, m, n, h, hc => RecLocalType.Branches.closedAt_mono' branches m n h hc
  | .mu body, m, n, h, hc => RecLocalType.closedAt_mono' body (m + 1) (n + 1) (by omega) hc
  | .var _, _, _, h, hc => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc ⊢
    omega

/-- Closedness of branch lists is monotone in the number of enclosing binders. -/
private theorem RecLocalType.Branches.closedAt_mono' {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (m n : Nat), m ≤ n →
      branches.closedAt m = true → branches.closedAt n = true
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, m, n, h, hc => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc ⊢
    exact ⟨RecLocalType.closedAt_mono' head m n h hc.1,
      RecLocalType.Branches.closedAt_mono' tail m n h hc.2⟩
end

mutual
/-- Shifting does not change a type closed under at most `cutoff` binders. -/
private theorem RecLocalType.liftAt_of_closedAt' {P S L : Type} :
    ∀ (G : RecLocalType P S L) (bound cutoff : Nat), bound ≤ cutoff →
      G.closedAt bound = true → G.liftAt cutoff = G
  | .end, _, _, _, _ => rfl
  | .send _ _ next, bound, cutoff, h, hc => by
    rw [show (RecLocalType.send _ _ next).liftAt cutoff = .send _ _ (next.liftAt cutoff)
      from rfl, RecLocalType.liftAt_of_closedAt' next bound cutoff h hc]
  | .recv _ _ next, bound, cutoff, h, hc => by
    rw [show (RecLocalType.recv _ _ next).liftAt cutoff = .recv _ _ (next.liftAt cutoff)
      from rfl, RecLocalType.liftAt_of_closedAt' next bound cutoff h hc]
  | .select _ branches, bound, cutoff, h, hc => by
    rw [show (RecLocalType.select _ branches).liftAt cutoff =
      .select _ (branches.liftAt cutoff) from rfl,
      RecLocalType.Branches.liftAt_of_closedAt' branches bound cutoff h hc]
  | .branch _ branches, bound, cutoff, h, hc => by
    rw [show (RecLocalType.branch _ branches).liftAt cutoff =
      .branch _ (branches.liftAt cutoff) from rfl,
      RecLocalType.Branches.liftAt_of_closedAt' branches bound cutoff h hc]
  | .mu body, bound, cutoff, h, hc => by
    rw [show (RecLocalType.mu body).liftAt cutoff = .mu (body.liftAt (cutoff + 1)) from rfl,
      RecLocalType.liftAt_of_closedAt' body (bound + 1) (cutoff + 1) (by omega) hc]
  | .var index, bound, cutoff, h, hc => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    simp only [RecType.liftAt]
    have h1 : ¬ cutoff ≤ index := by omega
    simp only [h1, ↓reduceIte]

/-- Shifting does not change a branch list closed under at most `cutoff` binders. -/
private theorem RecLocalType.Branches.liftAt_of_closedAt' {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (bound cutoff : Nat), bound ≤ cutoff →
      branches.closedAt bound = true → branches.liftAt cutoff = branches
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, bound, cutoff, h, hc => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc
    rw [show (RecLocalType.Branches.cons _ head tail).liftAt cutoff =
      .cons _ (head.liftAt cutoff) (tail.liftAt cutoff) from rfl,
      RecLocalType.liftAt_of_closedAt' head bound cutoff h hc.1,
      RecLocalType.Branches.liftAt_of_closedAt' tail bound cutoff h hc.2]
end

mutual
/-- Simultaneous substitution of closed types for the free indices (index `depth + j` becomes
`env[j]`); bound indices below `depth` are kept. -/
private def RecLocalType.envSubst {P S L : Type} :
    Nat → List (RecLocalType P S L) → RecLocalType P S L → RecLocalType P S L
  | _, _, .end => .end
  | depth, env, .send peer payload next =>
    .send peer payload (RecLocalType.envSubst depth env next)
  | depth, env, .recv peer payload next =>
    .recv peer payload (RecLocalType.envSubst depth env next)
  | depth, env, .select peer branches =>
    .select peer (RecLocalType.Branches.envSubst depth env branches)
  | depth, env, .branch peer branches =>
    .branch peer (RecLocalType.Branches.envSubst depth env branches)
  | depth, env, .mu body => .mu (RecLocalType.envSubst (depth + 1) env body)
  | depth, env, .var index =>
    if index < depth then .var index else env.getD (index - depth) (.var index)

/-- Simultaneous substitution in every continuation of a branch list. -/
private def RecLocalType.Branches.envSubst {P S L : Type} :
    Nat → List (RecLocalType P S L) → RecLocalType.Branches P S L →
      RecLocalType.Branches P S L
  | _, _, .nil => .nil
  | depth, env, .cons label head tail =>
    .cons label (RecLocalType.envSubst depth env head)
      (RecLocalType.Branches.envSubst depth env tail)
end

mutual
/-- Substitution of closed types closes the free indices. -/
private theorem RecLocalType.closedAt_envSubst {P S L : Type} :
    ∀ (G : RecLocalType P S L) (depth : Nat) (env : List (RecLocalType P S L)),
      G.closedAt (depth + env.length) = true → (∀ w ∈ env, w.closedAt 0 = true) →
        (RecLocalType.envSubst depth env G).closedAt depth = true
  | .end, _, _, _, _ => rfl
  | .send _ _ next, depth, env, hc, he =>
    RecLocalType.closedAt_envSubst next depth env hc he
  | .recv _ _ next, depth, env, hc, he =>
    RecLocalType.closedAt_envSubst next depth env hc he
  | .select _ branches, depth, env, hc, he =>
    RecLocalType.Branches.closedAt_envSubst branches depth env hc he
  | .branch _ branches, depth, env, hc, he =>
    RecLocalType.Branches.closedAt_envSubst branches depth env hc he
  | .mu body, depth, env, hc, he =>
    RecLocalType.closedAt_envSubst body (depth + 1) env (by
      have : depth + 1 + env.length = depth + env.length + 1 := by omega
      rw [this]
      exact hc) he
  | .var index, depth, env, hc, he => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    simp only [RecLocalType.envSubst]
    by_cases h1 : index < depth
    · simp only [h1, ↓reduceIte, RecType.closedAt, decide_eq_true_eq]
    · simp only [h1, ↓reduceIte]
      have h2 : index - depth < env.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      exact RecLocalType.closedAt_mono' _ 0 depth (Nat.zero_le _)
        (he _ (List.getElem_mem h2))

/-- Substitution of closed types in a branch list. -/
private theorem RecLocalType.Branches.closedAt_envSubst {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (depth : Nat) (env : List (RecLocalType P S L)),
      branches.closedAt (depth + env.length) = true → (∀ w ∈ env, w.closedAt 0 = true) →
        (RecLocalType.Branches.envSubst depth env branches).closedAt depth = true
  | .nil, _, _, _, _ => rfl
  | .cons _ head tail, depth, env, hc, he => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecLocalType.Branches.envSubst, RecType.Branches.closedAt,
      Bool.and_eq_true]
    exact ⟨RecLocalType.closedAt_envSubst head depth env hc.1 he,
      RecLocalType.Branches.closedAt_envSubst tail depth env hc.2 he⟩
end

mutual
/-- Substitution does not change a type with no free index at or above `index`. -/
private theorem RecLocalType.substAt_of_closedAt' {P S L : Type} :
    ∀ (G : RecLocalType P S L) (bound index : Nat) (value : RecLocalType P S L),
      G.closedAt bound = true → bound ≤ index → G.substAt index value = G
  | .end, _, _, _, _, _ => rfl
  | .send _ _ next, bound, index, value, hc, h => by
    simp only [RecType.substAt, RecLocalType.substAt_of_closedAt' next bound index value hc h]
  | .recv _ _ next, bound, index, value, hc, h => by
    simp only [RecType.substAt, RecLocalType.substAt_of_closedAt' next bound index value hc h]
  | .select _ branches, bound, index, value, hc, h => by
    simp only [RecType.substAt,
      RecLocalType.Branches.substAt_of_closedAt' branches bound index value hc h]
  | .branch _ branches, bound, index, value, hc, h => by
    simp only [RecType.substAt,
      RecLocalType.Branches.substAt_of_closedAt' branches bound index value hc h]
  | .mu body, bound, index, value, hc, h => by
    simp only [RecType.substAt,
      RecLocalType.substAt_of_closedAt' body (bound + 1) (index + 1) _ hc (by omega)]
  | .var other, bound, index, value, hc, h => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    have h1 : other < index := by omega
    simp only [RecType.substAt, h1, ↓reduceIte]

/-- Substitution does not change a closed branch list. -/
private theorem RecLocalType.Branches.substAt_of_closedAt' {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (bound index : Nat) (value : RecLocalType P S L),
      branches.closedAt bound = true → bound ≤ index → branches.substAt index value = branches
  | .nil, _, _, _, _, _ => rfl
  | .cons _ head tail, bound, index, value, hc, h => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecType.Branches.substAt,
      RecLocalType.substAt_of_closedAt' head bound index value hc.1 h,
      RecLocalType.Branches.substAt_of_closedAt' tail bound index value hc.2 h]
end

mutual
/-- Substituting for the innermost free index after a simultaneous substitution of the outer
ones is the simultaneous substitution of all of them. -/
private theorem RecLocalType.substAt_envSubst {P S L : Type} :
    ∀ (G : RecLocalType P S L) (depth : Nat) (value : RecLocalType P S L)
      (env : List (RecLocalType P S L)),
      G.closedAt (depth + 1 + env.length) = true → value.closedAt 0 = true →
        (∀ w ∈ env, w.closedAt 0 = true) →
          (RecLocalType.envSubst (depth + 1) env G).substAt depth value =
            RecLocalType.envSubst depth (value :: env) G
  | .end, _, _, _, _, _, _ => rfl
  | .send _ _ next, depth, value, env, hc, hv, he => by
    simp only [RecLocalType.envSubst, RecType.substAt,
      RecLocalType.substAt_envSubst next depth value env hc hv he]
  | .recv _ _ next, depth, value, env, hc, hv, he => by
    simp only [RecLocalType.envSubst, RecType.substAt,
      RecLocalType.substAt_envSubst next depth value env hc hv he]
  | .select _ branches, depth, value, env, hc, hv, he => by
    simp only [RecLocalType.envSubst, RecType.substAt,
      RecLocalType.Branches.substAt_envSubst branches depth value env hc hv he]
  | .branch _ branches, depth, value, env, hc, hv, he => by
    simp only [RecLocalType.envSubst, RecType.substAt,
      RecLocalType.Branches.substAt_envSubst branches depth value env hc hv he]
  | .mu body, depth, value, env, hc, hv, he => by
    simp only [RecLocalType.envSubst, RecType.substAt,
      RecLocalType.liftAt_of_closedAt' value 0 0 le_rfl hv]
    rw [RecLocalType.substAt_envSubst body (depth + 1) value env (by
      have : depth + 1 + 1 + env.length = depth + 1 + env.length + 1 := by omega
      rw [this]
      exact hc) hv he]
  | .var index, depth, value, env, hc, hv, he => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    simp only [RecLocalType.envSubst]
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
        exact RecLocalType.substAt_of_closedAt' _ 0 depth value
          (he _ (List.getElem_mem h4)) (Nat.zero_le _)

/-- The same composition for a branch list. -/
private theorem RecLocalType.Branches.substAt_envSubst {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (depth : Nat) (value : RecLocalType P S L)
      (env : List (RecLocalType P S L)),
      branches.closedAt (depth + 1 + env.length) = true → value.closedAt 0 = true →
        (∀ w ∈ env, w.closedAt 0 = true) →
          (RecLocalType.Branches.envSubst (depth + 1) env branches).substAt depth value =
            RecLocalType.Branches.envSubst depth (value :: env) branches
  | .nil, _, _, _, _, _, _ => rfl
  | .cons _ head tail, depth, value, env, hc, hv, he => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecLocalType.Branches.envSubst, RecType.Branches.substAt,
      RecLocalType.substAt_envSubst head depth value env hc.1 hv he,
      RecLocalType.Branches.substAt_envSubst tail depth value env hc.2 hv he]
end

mutual
/-- Substituting an empty environment does not change a type with no free index. -/
private theorem RecLocalType.envSubst_nil {P S L : Type} :
    ∀ (G : RecLocalType P S L) (depth : Nat), G.closedAt depth = true →
      RecLocalType.envSubst depth [] G = G
  | .end, _, _ => rfl
  | .send _ _ next, depth, hc => by
    simp only [RecLocalType.envSubst, RecLocalType.envSubst_nil next depth hc]
  | .recv _ _ next, depth, hc => by
    simp only [RecLocalType.envSubst, RecLocalType.envSubst_nil next depth hc]
  | .select _ branches, depth, hc => by
    simp only [RecLocalType.envSubst, RecLocalType.Branches.envSubst_nil branches depth hc]
  | .branch _ branches, depth, hc => by
    simp only [RecLocalType.envSubst, RecLocalType.Branches.envSubst_nil branches depth hc]
  | .mu body, depth, hc => by
    simp only [RecLocalType.envSubst, RecLocalType.envSubst_nil body (depth + 1) hc]
  | .var index, depth, hc => by
    simp only [RecType.closedAt, decide_eq_true_eq] at hc
    simp only [RecLocalType.envSubst, hc, ↓reduceIte]

/-- Substituting an empty environment in a branch list. -/
private theorem RecLocalType.Branches.envSubst_nil {P S L : Type} :
    ∀ (branches : RecLocalType.Branches P S L) (depth : Nat), branches.closedAt depth = true →
      RecLocalType.Branches.envSubst depth [] branches = branches
  | .nil, _, _ => rfl
  | .cons _ head tail, depth, hc => by
    simp only [RecType.Branches.closedAt, Bool.and_eq_true] at hc
    simp only [RecLocalType.Branches.envSubst, RecLocalType.envSubst_nil head depth hc.1,
      RecLocalType.Branches.envSubst_nil tail depth hc.2]
end

/-- `stackIndex` finds a position of the stack holding the node. -/
private theorem RecGlobalType.Graph.stackIndex_some {P S L : Type}
    {graph : RecGlobalType.Graph P S L} {z : Fin graph.size} :
    ∀ (stk : List (Fin graph.size)) (i : Nat), RecGlobalType.Graph.stackIndex z stk = some i →
      ∃ h : i < stk.length, stk[i] = z
  | [], _, h => by simp [RecGlobalType.Graph.stackIndex] at h
  | top :: rest, i, h => by
    simp only [RecGlobalType.Graph.stackIndex] at h
    split at h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨by simp, hz.symm⟩
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hl, he⟩ := RecGlobalType.Graph.stackIndex_some rest j hj
      exact ⟨by simp; omega, by simpa using he⟩

/-- `stackIndex` fails exactly off the stack. -/
private theorem RecGlobalType.Graph.stackIndex_none {P S L : Type}
    {graph : RecGlobalType.Graph P S L} {z : Fin graph.size} :
    ∀ (stk : List (Fin graph.size)), RecGlobalType.Graph.stackIndex z stk = none ↔ z ∉ stk
  | [] => by simp [RecGlobalType.Graph.stackIndex]
  | top :: rest => by
    simp only [RecGlobalType.Graph.stackIndex, List.mem_cons, not_or]
    split
    · rename_i hz
      simp [hz]
    · rename_i hz
      simp only [Option.map_eq_none_iff, RecGlobalType.Graph.stackIndex_none rest]
      exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩

mutual
/-- A readback is closed under its stack. -/
private theorem RecGlobalType.Graph.readback_closedAt {P S L : Type} [DecidableEq P]
    [DecidableEq L] (graph : RecGlobalType.Graph P S L) (r : P)
    (active : List (Fin graph.size)) :
    ∀ (fuel : Nat) (stk : List (Fin graph.size)) (z : Fin graph.size),
      (graph.readback r active fuel stk z).closedAt stk.length = true
  | 0, _, _ => by simp [RecGlobalType.Graph.readback, RecType.closedAt]
  | fuel + 1, stk, z => by
    simp only [RecGlobalType.Graph.readback]
    split
    · rename_i i hi
      obtain ⟨hl, -⟩ := RecGlobalType.Graph.stackIndex_some stk i hi
      simpa [RecType.closedAt] using hl
    · split
      · simpa [RecType.closedAt] using
          RecGlobalType.Graph.readback_closedAt graph r active fuel (z :: stk) _
      · simpa [RecType.closedAt] using
          RecGlobalType.Graph.readback_closedAt graph r active fuel (z :: stk) _
      · simpa [RecType.closedAt] using
          RecGlobalType.Graph.readback_branches_closedAt graph r active fuel (z :: stk) _
      · simpa [RecType.closedAt] using
          RecGlobalType.Graph.readback_branches_closedAt graph r active fuel (z :: stk) _
      · simp [RecType.closedAt]

/-- The branch list of a readback is closed under its stack. -/
private theorem RecGlobalType.Graph.readback_branches_closedAt {P S L : Type} [DecidableEq P]
    [DecidableEq L] (graph : RecGlobalType.Graph P S L) (r : P)
    (active : List (Fin graph.size)) (fuel : Nat) (stk : List (Fin graph.size)) :
    ∀ (targets : List (L × Fin graph.size)),
      (targets.foldr (fun entry rest => RecLocalType.Branches.cons entry.1
        (graph.readback r active fuel stk (graph.rep r active entry.2)) rest)
        RecLocalType.Branches.nil).closedAt stk.length = true
  | [] => rfl
  | e :: rest => by
    simp only [List.foldr_cons, RecType.Branches.closedAt, Bool.and_eq_true]
    exact ⟨RecGlobalType.Graph.readback_closedAt graph r active fuel stk _,
      RecGlobalType.Graph.readback_branches_closedAt graph r active fuel stk rest⟩
end

/-- Members of the readback family at a node: a readback under a stack of distinct nodes, with
the stack variables replaced by members at those nodes. -/
private inductive RecGlobalType.Graph.RBMem {P S L : Type} [DecidableEq P] [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) (r : P) (active : List (Fin graph.size)) :
    Fin graph.size → RecLocalType P S L → Prop where
  | mk {fuel : Nat} {stk : List (Fin graph.size)} {env : List (RecLocalType P S L)}
    {z : Fin graph.size} : stk.Nodup → stk.length = env.length →
    fuel + stk.length = graph.size + 1 →
    (∀ i (hi : i < stk.length) (he : i < env.length),
      RecGlobalType.Graph.RBMem graph r active stk[i] env[i]) →
    RecGlobalType.Graph.RBMem graph r active z
      ((graph.readback r active fuel stk z).envSubst 0 env)

/-- Members of the readback family are closed. -/
private theorem RecGlobalType.Graph.RBMem.closed {P S L : Type} [DecidableEq P] [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {z : Fin graph.size} {a : RecLocalType P S L}
    (h : RecGlobalType.Graph.RBMem graph r active z a) : a.closedAt 0 = true := by
  induction h with
  | @mk fuel stk env z _ hlen _ _ ih =>
    apply RecLocalType.closedAt_envSubst
    · rw [Nat.zero_add, ← hlen]
      exact RecGlobalType.Graph.readback_closedAt graph r active fuel stk z
    · intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact ih i (by omega) hi

/-- A member is a readback under a stack that does not hold its node. -/
private theorem RecGlobalType.Graph.RBMem.canonical {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {z : Fin graph.size} {a : RecLocalType P S L}
    (h : RecGlobalType.Graph.RBMem graph r active z a) :
    ∃ (fuel : Nat) (stk : List (Fin graph.size)) (env : List (RecLocalType P S L)),
      z ∉ stk ∧ stk.Nodup ∧ stk.length = env.length ∧ fuel + stk.length = graph.size + 1 ∧
      (∀ i (hi : i < stk.length) (he : i < env.length),
        RecGlobalType.Graph.RBMem graph r active stk[i] env[i]) ∧
      a = (graph.readback r active fuel stk z).envSubst 0 env := by
  induction h with
  | @mk fuel stk env z hnd hlen hfuel hmem ih =>
    by_cases hz : z ∈ stk
    · obtain ⟨i, hi⟩ : ∃ i, RecGlobalType.Graph.stackIndex z stk = some i := by
        cases h' : RecGlobalType.Graph.stackIndex z stk with
        | none => exact absurd ((RecGlobalType.Graph.stackIndex_none stk).1 h') (not_not.2 hz)
        | some i => exact ⟨i, rfl⟩
      obtain ⟨hil, hiz⟩ := RecGlobalType.Graph.stackIndex_some stk i hi
      have hcard := hnd.length_le_card
      rw [Fintype.card_fin] at hcard
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hrb : graph.readback r active (f + 1) stk z = .var i := by
        simp only [RecGlobalType.Graph.readback, hi]
      have hie : i < env.length := by omega
      obtain ⟨f', s', e', h1, h2, h3, h4, h5, h6⟩ := ih i hil hie
      refine ⟨f', s', e', hiz ▸ h1, h2, h3, h4, h5, ?_⟩
      rw [hrb]
      simp only [RecLocalType.envSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hie, Option.getD_some]
      rw [hiz] at h6
      exact h6
    · exact ⟨fuel, stk, env, hz, hnd, hlen, hfuel, hmem, rfl⟩

/-- The head of a member unfolds one readback binder. -/
private theorem RecGlobalType.Graph.hnf_mu_send {P S L : Type} (q : P) (u : S)
    (W : RecLocalType P S L) :
    (RecLocalType.mu (.send q u W)).hnf = .send q u (W.substAt 0 (.mu (.send q u W))) := by
  simp [RecType.hnf, RecType.leadingMus, RecType.unfold, RecType.substAt]

/-- The head of a member unfolds one readback binder. -/
private theorem RecGlobalType.Graph.hnf_mu_recv {P S L : Type} (p : P) (u : S)
    (W : RecLocalType P S L) :
    (RecLocalType.mu (.recv p u W)).hnf = .recv p u (W.substAt 0 (.mu (.recv p u W))) := by
  simp [RecType.hnf, RecType.leadingMus, RecType.unfold, RecType.substAt]

/-- The head of a member unfolds one readback binder. -/
private theorem RecGlobalType.Graph.hnf_mu_select {P S L : Type} (q : P)
    (bs : RecLocalType.Branches P S L) :
    (RecLocalType.mu (.select q bs)).hnf = .select q (bs.substAt 0 (.mu (.select q bs))) := by
  simp [RecType.hnf, RecType.leadingMus, RecType.unfold, RecType.substAt]

/-- The head of a member unfolds one readback binder. -/
private theorem RecGlobalType.Graph.hnf_mu_branch {P S L : Type} (p : P)
    (bs : RecLocalType.Branches P S L) :
    (RecLocalType.mu (.branch p bs)).hnf = .branch p (bs.substAt 0 (.mu (.branch p bs))) := by
  simp [RecType.hnf, RecType.leadingMus, RecType.unfold, RecType.substAt]

/-- Lookups and labels of an unfolded readback branch list. -/
private theorem RecGlobalType.Graph.readback_branches_unfold {P S L : Type} [DecidableEq P]
    [DecidableEq L] (graph : RecGlobalType.Graph P S L) (r : P)
    (active : List (Fin graph.size)) (fuel : Nat) (stk : List (Fin graph.size))
    (env : List (RecLocalType P S L)) (a : RecLocalType P S L) (ha : a.closedAt 0 = true)
    (henv : ∀ w ∈ env, w.closedAt 0 = true) (hlen : stk.length = env.length + 1) :
    ∀ (targets : List (L × Fin graph.size)),
      (∀ l, (((targets.foldr (fun entry rest => RecLocalType.Branches.cons entry.1
        (graph.readback r active fuel stk (graph.rep r active entry.2)) rest)
        RecLocalType.Branches.nil).envSubst 1 env).substAt 0 a).lookup l =
          (List.lookup l targets).map fun t =>
            (graph.readback r active fuel stk (graph.rep r active t)).envSubst 0 (a :: env)) ∧
      (((targets.foldr (fun entry rest => RecLocalType.Branches.cons entry.1
        (graph.readback r active fuel stk (graph.rep r active entry.2)) rest)
        RecLocalType.Branches.nil).envSubst 1 env).substAt 0 a).labels =
          targets.map Prod.fst
  | [] => ⟨fun l => rfl, rfl⟩
  | (l0, t0) :: rest => by
    obtain ⟨ih1, ih2⟩ := RecGlobalType.Graph.readback_branches_unfold graph r active fuel stk env
      a ha henv hlen rest
    have hcomp := RecLocalType.substAt_envSubst
      (graph.readback r active fuel stk (graph.rep r active t0)) 0 a env
      (by rw [Nat.zero_add, Nat.add_comm, ← hlen]
          exact RecGlobalType.Graph.readback_closedAt graph r active fuel stk _) ha henv
    simp only [List.foldr_cons, RecLocalType.Branches.envSubst, RecType.Branches.substAt]
    refine ⟨fun l => ?_, ?_⟩
    · by_cases hl : l = l0
      · subst hl
        simp [RecType.Branches.lookup, hcomp]
      · simp only [RecType.Branches.lookup, hl, ↓reduceIte, lookup_cons_ite']
        exact ih1 l
    · simp only [RecType.Branches.labels, RecType.Branches.entries,
        List.map_cons] at ih2 ⊢
      rw [ih2]

/-- A label has a successor exactly when it is a label of the list. -/
private theorem labelLookup_isSome_iff {L α : Type} [DecidableEq L] (l : L) :
    ∀ (entries : List (L × α)), (List.lookup l entries).isSome = true ↔ l ∈ entries.map Prod.fst
  | [] => by simp
  | (l0, v0) :: rest => by
    by_cases hl : l = l0
    · simp [hl]
    · simp only [lookup_cons_ite', hl, ↓reduceIte, List.map_cons, List.mem_cons, false_or]
      exact labelLookup_isSome_iff l rest

/-- Successors found under one label of both lists are in `RecType.Graph.labelPairs`. -/
private theorem labelPairs_mem' {L α β : Type} [DecidableEq L] {entries : List (L × α)}
    {entries' : List (L × β)} {label : L} {a : α} {b : β}
    (ha : List.lookup label entries = some a) (hb : List.lookup label entries' = some b) :
    (a, b) ∈ RecType.Graph.labelPairs entries entries' := by
  unfold RecType.Graph.labelPairs
  refine List.mem_filterMap.2 ⟨(label, a), labelLookup_mem' label entries a ha, ?_⟩
  simp [ha, hb]

/-- `RecType.Graph.sameLabels` compares the label sets. -/
private theorem sameLabels_spec {L α β : Type} [DecidableEq L] {entries : List (L × α)}
    {entries' : List (L × β)} (h : RecType.Graph.sameLabels entries entries' = true) (l : L) :
    l ∈ entries.map Prod.fst ↔ l ∈ entries'.map Prod.fst := by
  simp only [RecType.Graph.sameLabels, Bool.and_eq_true, List.all_eq_true] at h
  rw [← labelLookup_isSome_iff, ← labelLookup_isSome_iff]
  constructor
  · intro hl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
    exact h.1 (l, v) (labelLookup_mem' l entries v hv)
  · intro hl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
    exact h.2 (l, v) (labelLookup_mem' l entries' v hv)

/-- The possible results of a successful local head check. -/
private theorem RecGlobalType.Graph.localPairCheck_some {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P}
    {active : List (Fin graph.size)} {a b : Fin graph.size}
    {next : List (Fin graph.size × Fin graph.size)}
    (h : graph.localPairCheck r active a b = some next) :
    (graph.localNode r active a = some .end ∧ graph.localNode r active b = some .end) ∨
    (∃ q u x y, graph.localNode r active a = some (.send q u x) ∧
      graph.localNode r active b = some (.send q u y) ∧
      next = [(graph.rep r active x, graph.rep r active y)]) ∨
    (∃ p u x y, graph.localNode r active a = some (.recv p u x) ∧
      graph.localNode r active b = some (.recv p u y) ∧
      next = [(graph.rep r active x, graph.rep r active y)]) ∨
    (∃ q ts ts', graph.localNode r active a = some (.select q ts) ∧
      graph.localNode r active b = some (.select q ts') ∧ RecType.Graph.sameLabels ts ts' = true ∧
      next = (RecType.Graph.labelPairs ts ts').map fun pair => (graph.rep r active pair.1,
        graph.rep r active pair.2)) ∨
    (∃ p ts ts', graph.localNode r active a = some (.branch p ts) ∧
      graph.localNode r active b = some (.branch p ts') ∧ RecType.Graph.sameLabels ts ts' = true ∧
      next = (RecType.Graph.labelPairs ts ts').map fun pair => (graph.rep r active pair.1,
        graph.rep r active pair.2)) := by
  unfold RecGlobalType.Graph.localPairCheck at h
  generalize ha : graph.localNode r active a = na at h
  generalize hb : graph.localNode r active b = nb at h
  rcases na with _ | (_ | ⟨⟨_ | _, q, u⟩, x⟩ | ⟨⟨_ | _, q⟩, ts⟩ | _) <;>
    rcases nb with _ | (_ | ⟨⟨_ | _, q', u'⟩, y⟩ | ⟨⟨_ | _, q'⟩, ts'⟩ | _) <;>
    simp only [reduceCtorEq] at h
  · exact Or.inl ⟨rfl, rfl⟩
  · split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, (Option.some.inj h).symm⟩))
    · cases h
  · split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      exact Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, (Option.some.inj h).symm⟩)
    · cases h
  · split at h
    · rename_i hc
      obtain ⟨rfl, hs⟩ := hc
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, hs,
        (Option.some.inj h).symm⟩)))
    · cases h
  · split at h
    · rename_i hc
      obtain ⟨rfl, hs⟩ := hc
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, hs,
        (Option.some.inj h).symm⟩)))
    · cases h

/-- Soundness of the local exploration: a `true` answer leaves a set of checked pairs closed
under successors and containing every pair that was seen or pending. -/
private theorem RecGlobalType.Graph.localExplore_sound {P S L : Type}
    (graph : RecGlobalType.Graph P S L)
    (check : Fin graph.size → Fin graph.size → Option (List (Fin graph.size × Fin graph.size))) :
    ∀ (fuel : Nat) (work seen : List (Fin graph.size × Fin graph.size)),
      graph.localExplore check fuel work seen = true →
      (∀ p ∈ seen, ∃ next, check p.1 p.2 = some next ∧ ∀ q ∈ next, q ∈ seen ∨ q ∈ work) →
      ∃ seen' : List (Fin graph.size × Fin graph.size),
        (∀ p ∈ seen', ∃ next, check p.1 p.2 = some next ∧ ∀ q ∈ next, q ∈ seen') ∧
        ∀ p, (p ∈ seen ∨ p ∈ work) → p ∈ seen'
  | 0, _, _, h, _ => by simp [RecGlobalType.Graph.localExplore] at h
  | _ + 1, [], seen, _, hinv => ⟨seen, fun p hp => by
      obtain ⟨next, h1, h2⟩ := hinv p hp
      exact ⟨next, h1, fun q hq => (h2 q hq).resolve_right (by simp)⟩,
      fun p hp => hp.resolve_right (by simp)⟩
  | fuel + 1, (a, b) :: rest, seen, h, hinv => by
    simp only [RecGlobalType.Graph.localExplore] at h
    split at h
    · rename_i hcon
      have hmem : (a, b) ∈ seen := List.contains_iff_mem.1 hcon
      obtain ⟨seen', h1, h2⟩ := RecGlobalType.Graph.localExplore_sound graph check fuel rest seen
        h (fun p hp => by
          obtain ⟨next, hn1, hn2⟩ := hinv p hp
          refine ⟨next, hn1, fun q hq => ?_⟩
          rcases hn2 q hq with hq | hq
          · exact Or.inl hq
          · rcases List.mem_cons.1 hq with rfl | hq
            · exact Or.inl hmem
            · exact Or.inr hq)
      refine ⟨seen', h1, fun p hp => ?_⟩
      rcases hp with hp | hp
      · exact h2 p (Or.inl hp)
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact h2 _ (Or.inl hmem)
        · exact h2 p (Or.inr hp)
    · split at h
      · cases h
      · rename_i next hnext
        obtain ⟨seen', h1, h2⟩ := RecGlobalType.Graph.localExplore_sound graph check fuel
          (next ++ rest) ((a, b) :: seen) h (fun p hp => by
            rcases List.mem_cons.1 hp with rfl | hp
            · exact ⟨next, hnext, fun q hq => Or.inr (List.mem_append_left _ hq)⟩
            · obtain ⟨next', hn1, hn2⟩ := hinv p hp
              refine ⟨next', hn1, fun q hq => ?_⟩
              rcases hn2 q hq with hq | hq
              · exact Or.inl (List.mem_cons_of_mem _ hq)
              · rcases List.mem_cons.1 hq with rfl | hq
                · exact Or.inl List.mem_cons_self
                · exact Or.inr (List.mem_append_right _ hq))
        refine ⟨seen', h1, fun p hp => ?_⟩
        rcases hp with hp | hp
        · exact h2 p (Or.inl (List.mem_cons_of_mem _ hp))
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact h2 _ (Or.inl List.mem_cons_self)
          · exact h2 p (Or.inr (List.mem_append_right _ hp))

/-- A member unfolds to a readback with positive fuel under a stack without its node. -/
private theorem RecGlobalType.Graph.RBMem.step {P S L : Type} [DecidableEq P] [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {z : Fin graph.size} {a : RecLocalType P S L}
    (h : RecGlobalType.Graph.RBMem graph r active z a) :
    ∃ (f : Nat) (stk : List (Fin graph.size)) (env : List (RecLocalType P S L)),
      z ∉ stk ∧ stk.Nodup ∧ stk.length = env.length ∧ f + (stk.length + 1) = graph.size + 1 ∧
      (∀ i (hi : i < stk.length) (he : i < env.length),
        RecGlobalType.Graph.RBMem graph r active stk[i] env[i]) ∧
      a = (graph.readback r active (f + 1) stk z).envSubst 0 env := by
  obtain ⟨fuel, stk, env, hz, hnd, hlen, hfuel, hmem, rfl⟩ := h.canonical
  have hcard := (List.nodup_cons.2 ⟨hz, hnd⟩).length_le_card
  rw [Fintype.card_fin, List.length_cons] at hcard
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  exact ⟨f, stk, env, hz, hnd, hlen, by omega, hmem, rfl⟩

/-- Members of the environment are closed. -/
private theorem RecGlobalType.Graph.RBMem.env_closed {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {stk : List (Fin graph.size)} {env : List (RecLocalType P S L)}
    (hlen : stk.length = env.length)
    (hmem : ∀ i (hi : i < stk.length) (he : i < env.length),
      RecGlobalType.Graph.RBMem graph r active stk[i] env[i]) :
    ∀ w ∈ env, w.closedAt 0 = true := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  exact (hmem i (by omega) hi).closed

/-- The continuation of a member, read back under the member's node pushed on the stack. -/
private theorem RecGlobalType.Graph.RBMem.cont {P S L : Type} [DecidableEq P] [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {z : Fin graph.size} {a : RecLocalType P S L}
    (h : RecGlobalType.Graph.RBMem graph r active z a) {f : Nat} {stk : List (Fin graph.size)}
    {env : List (RecLocalType P S L)} (hz : z ∉ stk) (hnd : stk.Nodup)
    (hlen : stk.length = env.length) (hf : f + (stk.length + 1) = graph.size + 1)
    (hmem : ∀ i (hi : i < stk.length) (he : i < env.length),
      RecGlobalType.Graph.RBMem graph r active stk[i] env[i]) (y : Fin graph.size) :
    RecGlobalType.Graph.RBMem graph r active y
      ((graph.readback r active f (z :: stk) y).envSubst 0 (a :: env)) := by
  refine .mk (List.nodup_cons.2 ⟨hz, hnd⟩) (by simp [hlen]) (by simp only [List.length_cons]; omega)
    fun i hi he => ?_
  cases i with
  | zero => simpa using h
  | succ i => simpa using hmem i (by simpa using hi) (by simpa using he)

/-- A member at a node whose local node is `end`, missing or an alias is `end`. -/
private theorem RecGlobalType.Graph.RBMem.hnf_end {P S L : Type} [DecidableEq P] [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {z : Fin graph.size} {a : RecLocalType P S L}
    (h : RecGlobalType.Graph.RBMem graph r active z a)
    (hn : graph.localNode r active z = some .end ∨ graph.localNode r active z = none ∨
      ∃ t, graph.localNode r active z = some (.alias t)) : a.hnf = .end := by
  obtain ⟨f, stk, env, hz, -, -, -, -, rfl⟩ := h.step
  have hrb : graph.readback r active (f + 1) stk z = .end := by
    rcases hn with hn | hn | ⟨t, hn⟩ <;>
      simp only [RecGlobalType.Graph.readback, (RecGlobalType.Graph.stackIndex_none stk).2 hz, hn]
  rw [hrb]
  simp [RecLocalType.envSubst, RecType.hnf, RecType.leadingMus]

/-- A member at a send node unfolds to a send whose continuation is a member at the
representative of the next node. -/
private theorem RecGlobalType.Graph.RBMem.hnf_send {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {z : Fin graph.size} {a : RecLocalType P S L}
    (h : RecGlobalType.Graph.RBMem graph r active z a) {q : P} {u : S} {n : Fin graph.size}
    (hn : graph.localNode r active z = some (.send q u n)) :
    ∃ c, a.hnf = .send q u c ∧
      RecGlobalType.Graph.RBMem graph r active (graph.rep r active n) c := by
  obtain ⟨f, stk, env, hz, hnd, hlen, hf, hmem, ha⟩ := h.step
  have henv := RecGlobalType.Graph.RBMem.env_closed hlen hmem
  set X := graph.readback r active f (z :: stk) (graph.rep r active n)
  have ha2 : a = .mu (.send q u (X.envSubst 1 env)) := by
    rw [ha]
    simp only [RecGlobalType.Graph.readback, (RecGlobalType.Graph.stackIndex_none stk).2 hz, hn,
      RecLocalType.envSubst, X]
  have hX : X.closedAt (0 + 1 + env.length) = true := by
    have := RecGlobalType.Graph.readback_closedAt graph r active f (z :: stk)
      (graph.rep r active n)
    simpa [hlen, Nat.add_comm] using this
  refine ⟨X.envSubst 0 (a :: env), ?_, h.cont hz hnd hlen hf hmem _⟩
  calc a.hnf = (RecLocalType.mu (.send q u (X.envSubst 1 env))).hnf := by rw [← ha2]
    _ = .send q u ((X.envSubst 1 env).substAt 0 (.mu (.send q u (X.envSubst 1 env)))) :=
      RecGlobalType.Graph.hnf_mu_send q u _
    _ = .send q u ((X.envSubst 1 env).substAt 0 a) := by rw [ha2]
    _ = .send q u (X.envSubst 0 (a :: env)) := by
      rw [RecLocalType.substAt_envSubst X 0 a env hX h.closed henv]

/-- A member at a receive node unfolds to a receive whose continuation is a member at the
representative of the next node. -/
private theorem RecGlobalType.Graph.RBMem.hnf_recv {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {z : Fin graph.size} {a : RecLocalType P S L}
    (h : RecGlobalType.Graph.RBMem graph r active z a) {p : P} {u : S} {n : Fin graph.size}
    (hn : graph.localNode r active z = some (.recv p u n)) :
    ∃ c, a.hnf = .recv p u c ∧
      RecGlobalType.Graph.RBMem graph r active (graph.rep r active n) c := by
  obtain ⟨f, stk, env, hz, hnd, hlen, hf, hmem, ha⟩ := h.step
  have henv := RecGlobalType.Graph.RBMem.env_closed hlen hmem
  set X := graph.readback r active f (z :: stk) (graph.rep r active n)
  have ha2 : a = .mu (.recv p u (X.envSubst 1 env)) := by
    rw [ha]
    simp only [RecGlobalType.Graph.readback, (RecGlobalType.Graph.stackIndex_none stk).2 hz, hn,
      RecLocalType.envSubst, X]
  have hX : X.closedAt (0 + 1 + env.length) = true := by
    have := RecGlobalType.Graph.readback_closedAt graph r active f (z :: stk)
      (graph.rep r active n)
    simpa [hlen, Nat.add_comm] using this
  refine ⟨X.envSubst 0 (a :: env), ?_, h.cont hz hnd hlen hf hmem _⟩
  calc a.hnf = (RecLocalType.mu (.recv p u (X.envSubst 1 env))).hnf := by rw [← ha2]
    _ = .recv p u ((X.envSubst 1 env).substAt 0 (.mu (.recv p u (X.envSubst 1 env)))) :=
      RecGlobalType.Graph.hnf_mu_recv p u _
    _ = .recv p u ((X.envSubst 1 env).substAt 0 a) := by rw [ha2]
    _ = .recv p u (X.envSubst 0 (a :: env)) := by
      rw [RecLocalType.substAt_envSubst X 0 a env hX h.closed henv]

/-- A member at a select node unfolds to a select whose labels and continuations follow the
node's targets. -/
private theorem RecGlobalType.Graph.RBMem.hnf_select {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {z : Fin graph.size} {a : RecLocalType P S L}
    (h : RecGlobalType.Graph.RBMem graph r active z a) {q : P}
    {ts : List (L × Fin graph.size)} (hn : graph.localNode r active z = some (.select q ts)) :
    ∃ bs, a.hnf = .select q bs ∧ (∀ l, l ∈ bs.labels ↔ l ∈ ts.map Prod.fst) ∧
      (∀ l c, bs.lookup l = some c → ∃ t, List.lookup l ts = some t ∧
        RecGlobalType.Graph.RBMem graph r active (graph.rep r active t) c) ∧
      ∀ l t, List.lookup l ts = some t → ∃ c, bs.lookup l = some c ∧
        RecGlobalType.Graph.RBMem graph r active (graph.rep r active t) c := by
  obtain ⟨f, stk, env, hz, hnd, hlen, hf, hmem, ha⟩ := h.step
  have henv := RecGlobalType.Graph.RBMem.env_closed hlen hmem
  set B := ts.foldr (fun entry rest => RecLocalType.Branches.cons entry.1
    (graph.readback r active f (z :: stk) (graph.rep r active entry.2)) rest)
    RecLocalType.Branches.nil
  have ha2 : a = .mu (.select q (B.envSubst 1 env)) := by
    rw [ha]
    simp only [RecGlobalType.Graph.readback, (RecGlobalType.Graph.stackIndex_none stk).2 hz, hn,
      RecLocalType.envSubst, B]
  obtain ⟨hlook, hlab⟩ := RecGlobalType.Graph.readback_branches_unfold graph r active f
    (z :: stk) env a h.closed henv (by simp [hlen]) ts
  refine ⟨(B.envSubst 1 env).substAt 0 a, ?_, fun l => ?_, fun l c hc => ?_, fun l t ht => ?_⟩
  · calc a.hnf = (RecLocalType.mu (.select q (B.envSubst 1 env))).hnf := by rw [← ha2]
      _ = .select q ((B.envSubst 1 env).substAt 0 (.mu (.select q (B.envSubst 1 env)))) :=
        RecGlobalType.Graph.hnf_mu_select q _
      _ = .select q ((B.envSubst 1 env).substAt 0 a) := by rw [ha2]
  · rw [hlab]
  · rw [hlook l] at hc
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hc
    exact ⟨t, ht, h.cont hz hnd hlen hf hmem _⟩
  · refine ⟨_, by rw [hlook l, ht]; rfl, h.cont hz hnd hlen hf hmem _⟩

/-- A member at a branch node unfolds to a branch whose labels and continuations follow the
node's targets. -/
private theorem RecGlobalType.Graph.RBMem.hnf_branch {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {z : Fin graph.size} {a : RecLocalType P S L}
    (h : RecGlobalType.Graph.RBMem graph r active z a) {p : P}
    {ts : List (L × Fin graph.size)} (hn : graph.localNode r active z = some (.branch p ts)) :
    ∃ bs, a.hnf = .branch p bs ∧ (∀ l, l ∈ bs.labels ↔ l ∈ ts.map Prod.fst) ∧
      (∀ l c, bs.lookup l = some c → ∃ t, List.lookup l ts = some t ∧
        RecGlobalType.Graph.RBMem graph r active (graph.rep r active t) c) ∧
      ∀ l t, List.lookup l ts = some t → ∃ c, bs.lookup l = some c ∧
        RecGlobalType.Graph.RBMem graph r active (graph.rep r active t) c := by
  obtain ⟨f, stk, env, hz, hnd, hlen, hf, hmem, ha⟩ := h.step
  have henv := RecGlobalType.Graph.RBMem.env_closed hlen hmem
  set B := ts.foldr (fun entry rest => RecLocalType.Branches.cons entry.1
    (graph.readback r active f (z :: stk) (graph.rep r active entry.2)) rest)
    RecLocalType.Branches.nil
  have ha2 : a = .mu (.branch p (B.envSubst 1 env)) := by
    rw [ha]
    simp only [RecGlobalType.Graph.readback, (RecGlobalType.Graph.stackIndex_none stk).2 hz, hn,
      RecLocalType.envSubst, B]
  obtain ⟨hlook, hlab⟩ := RecGlobalType.Graph.readback_branches_unfold graph r active f
    (z :: stk) env a h.closed henv (by simp [hlen]) ts
  refine ⟨(B.envSubst 1 env).substAt 0 a, ?_, fun l => ?_, fun l c hc => ?_, fun l t ht => ?_⟩
  · calc a.hnf = (RecLocalType.mu (.branch p (B.envSubst 1 env))).hnf := by rw [← ha2]
      _ = .branch p ((B.envSubst 1 env).substAt 0 (.mu (.branch p (B.envSubst 1 env)))) :=
        RecGlobalType.Graph.hnf_mu_branch p _
      _ = .branch p ((B.envSubst 1 env).substAt 0 a) := by rw [ha2]
  · rw [hlab]
  · rw [hlook l] at hc
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hc
    exact ⟨t, ht, h.cont hz hnd hlen hf hmem _⟩
  · refine ⟨_, by rw [hlook l, ht]; rfl, h.cont hz hnd hlen hf hmem _⟩

/-- Members at one node, or at the two nodes of a pair in a set closed under the local head
check, are tree-equal. -/
private theorem RecGlobalType.Graph.rbMem_treeEq {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    (seen : List (Fin graph.size × Fin graph.size))
    (hseen : ∀ p ∈ seen, ∃ next, graph.localPairCheck r active p.1 p.2 = some next ∧
      ∀ p' ∈ next, p' ∈ seen)
    {z z' : Fin graph.size} {a b : RecLocalType P S L}
    (ha : RecGlobalType.Graph.RBMem graph r active z a)
    (hb : RecGlobalType.Graph.RBMem graph r active z' b) (hzz : z = z' ∨ (z, z') ∈ seen) :
    a.TreeEq b := by
  refine RecType.TreeEq.coind (R := fun a b => ∃ z z',
    RecGlobalType.Graph.RBMem graph r active z a ∧ RecGlobalType.Graph.RBMem graph r active z' b ∧
      (z = z' ∨ (z, z') ∈ seen)) ?_ ⟨z, z', ha, hb, hzz⟩
  rintro a b ⟨z, z', ha, hb, hzz | hzz⟩
  · subst hzz
    rcases hloc : graph.localNode r active z with _ |
      (_ | ⟨⟨_ | _, q, u⟩, n⟩ | ⟨⟨_ | _, q⟩, ts⟩ | t)
    · rw [ha.hnf_end (Or.inr (Or.inl hloc)), hb.hnf_end (Or.inr (Or.inl hloc))]
      exact .done
    · rw [ha.hnf_end (Or.inl hloc), hb.hnf_end (Or.inl hloc)]
      exact .done
    · obtain ⟨c, hc, hcm⟩ := ha.hnf_recv hloc
      obtain ⟨d, hd, hdm⟩ := hb.hnf_recv hloc
      rw [hc, hd]
      exact .act ⟨_, _, hcm, hdm, Or.inl rfl⟩
    · obtain ⟨c, hc, hcm⟩ := ha.hnf_send hloc
      obtain ⟨d, hd, hdm⟩ := hb.hnf_send hloc
      rw [hc, hd]
      exact .act ⟨_, _, hcm, hdm, Or.inl rfl⟩
    · obtain ⟨bs, hbs, hl1, hc1, -⟩ := ha.hnf_branch hloc
      obtain ⟨bs', hbs', hl2, hc2, -⟩ := hb.hnf_branch hloc
      rw [hbs, hbs']
      refine .choice (fun l => (hl1 l).trans (hl2 l).symm) fun l A B hA hB => ?_
      obtain ⟨t, ht, hA'⟩ := hc1 l A hA
      obtain ⟨t', ht', hB'⟩ := hc2 l B hB
      rw [ht] at ht'
      cases ht'
      exact ⟨_, _, hA', hB', Or.inl rfl⟩
    · obtain ⟨bs, hbs, hl1, hc1, -⟩ := ha.hnf_select hloc
      obtain ⟨bs', hbs', hl2, hc2, -⟩ := hb.hnf_select hloc
      rw [hbs, hbs']
      refine .choice (fun l => (hl1 l).trans (hl2 l).symm) fun l A B hA hB => ?_
      obtain ⟨t, ht, hA'⟩ := hc1 l A hA
      obtain ⟨t', ht', hB'⟩ := hc2 l B hB
      rw [ht] at ht'
      cases ht'
      exact ⟨_, _, hA', hB', Or.inl rfl⟩
    · rw [ha.hnf_end (Or.inr (Or.inr ⟨t, hloc⟩)), hb.hnf_end (Or.inr (Or.inr ⟨t, hloc⟩))]
      exact .done
  · obtain ⟨next, hchk, hnext⟩ := hseen _ hzz
    rcases RecGlobalType.Graph.localPairCheck_some hchk with ⟨h1, h2⟩ |
      ⟨q, u, x, y, h1, h2, rfl⟩ | ⟨p, u, x, y, h1, h2, rfl⟩ | ⟨q, ts, ts', h1, h2, hs, rfl⟩ |
      ⟨p, ts, ts', h1, h2, hs, rfl⟩
    · rw [ha.hnf_end (Or.inl h1), hb.hnf_end (Or.inl h2)]
      exact .done
    · obtain ⟨c, hc, hcm⟩ := ha.hnf_send h1
      obtain ⟨d, hd, hdm⟩ := hb.hnf_send h2
      rw [hc, hd]
      exact .act ⟨_, _, hcm, hdm, Or.inr (hnext _ List.mem_cons_self)⟩
    · obtain ⟨c, hc, hcm⟩ := ha.hnf_recv h1
      obtain ⟨d, hd, hdm⟩ := hb.hnf_recv h2
      rw [hc, hd]
      exact .act ⟨_, _, hcm, hdm, Or.inr (hnext _ List.mem_cons_self)⟩
    · obtain ⟨bs, hbs, hl1, hc1, -⟩ := ha.hnf_select h1
      obtain ⟨bs', hbs', hl2, hc2, -⟩ := hb.hnf_select h2
      rw [hbs, hbs']
      refine .choice (fun l => (hl1 l).trans ((sameLabels_spec hs l).trans (hl2 l).symm))
        fun l A B hA hB => ?_
      obtain ⟨t, ht, hA'⟩ := hc1 l A hA
      obtain ⟨t', ht', hB'⟩ := hc2 l B hB
      exact ⟨_, _, hA', hB', Or.inr (hnext _ (List.mem_map.2 ⟨(t, t'), labelPairs_mem' ht ht',
        rfl⟩))⟩
    · obtain ⟨bs, hbs, hl1, hc1, -⟩ := ha.hnf_branch h1
      obtain ⟨bs', hbs', hl2, hc2, -⟩ := hb.hnf_branch h2
      rw [hbs, hbs']
      refine .choice (fun l => (hl1 l).trans ((sameLabels_spec hs l).trans (hl2 l).symm))
        fun l A B hA hB => ?_
      obtain ⟨t, ht, hA'⟩ := hc1 l A hA
      obtain ⟨t', ht', hB'⟩ := hc2 l B hB
      exact ⟨_, _, hA', hB', Or.inr (hnext _ (List.mem_map.2 ⟨(t, t'), labelPairs_mem' ht ht',
        rfl⟩))⟩

/-- Successors followed when collecting leaves. -/
private theorem RecGlobalType.Graph.mem_leafSuccs {P S L : Type} [DecidableEq P] [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {x y : Fin graph.size} :
    y ∈ graph.leafSuccs r active x ↔ graph.activeSilentB r active x = true ∧ y ∈ graph.succs x := by
  unfold RecGlobalType.Graph.leafSuccs
  split <;> simp_all

/-- The leaves of a node. -/
private theorem RecGlobalType.Graph.mem_leaves {P S L : Type} [DecidableEq P] [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {x y : Fin graph.size} :
    y ∈ graph.leaves r active x ↔ RecGlobalType.Graph.Reach (graph.leafSuccs r active) [x] y ∧
      graph.activeSilentB r active y = false := by
  unfold RecGlobalType.Graph.leaves
  rw [List.mem_filter, RecGlobalType.Graph.mem_reachFrom, Bool.not_eq_true']

/-- A closure with an empty worklist returns the seen nodes. -/
private theorem RecGlobalType.Graph.closure_nil {P S L : Type} (graph : RecGlobalType.Graph P S L)
    (next : Fin graph.size → List (Fin graph.size)) (seen : List (Fin graph.size)) :
    ∀ fuel, graph.closure next fuel [] seen = seen
  | 0 => rfl
  | _ + 1 => rfl

/-- A node that is not silent and active is its own representative. -/
private theorem RecGlobalType.Graph.rep_of_not_activeSilent {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {x : Fin graph.size} (h : graph.activeSilentB r active x = false) :
    graph.rep r active x = x := by
  have hnil : graph.leafSuccs r active x = [] := by
    unfold RecGlobalType.Graph.leafSuccs
    simp [h]
  have hreach : graph.reachFrom (graph.leafSuccs r active) [x] = [x] := by
    unfold RecGlobalType.Graph.reachFrom
    simp only [RecGlobalType.Graph.closure, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
      hnil, List.nil_append, RecGlobalType.Graph.closure_nil]
  unfold RecGlobalType.Graph.rep RecGlobalType.Graph.leaves
  rw [hreach]
  simp [h]

/-- The representative of a node with leaves is one of them. -/
private theorem RecGlobalType.Graph.rep_mem_leaves {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {x : Fin graph.size} (h : graph.leaves r active x ≠ []) :
    graph.rep r active x ∈ graph.leaves r active x := by
  unfold RecGlobalType.Graph.rep
  obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil h
  rw [hy]
  exact List.mem_cons_self

/-- A path of leaf successors ending at a node where `r` is not dormant follows silent edges. -/
private theorem RecGlobalType.Graph.reach_silent_of_leaf {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {w v : Fin graph.size} (h : RecGlobalType.Graph.Reach (graph.leafSuccs r active) [w] v)
    (hv : v ∈ active) : RecGlobalType.Graph.Reach (graph.silentSuccs r active) [w] v := by
  induction h with
  | base hx => exact .base hx
  | @step u v hu huv ih =>
    obtain ⟨hact, hs⟩ := RecGlobalType.Graph.mem_leafSuccs.1 huv
    have hu' : u ∈ active := by
      unfold RecGlobalType.Graph.activeSilentB at hact
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hact
      exact hact.1
    refine .step (ih hu') ?_
    unfold RecGlobalType.Graph.activeSilentB at hact
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hact
    exact RecGlobalType.Graph.mem_silentSuccs.2 ⟨hact, hs, hv⟩

/-- The leaf measure of a node: the number of nodes reachable along leaf successors. -/
private def RecGlobalType.Graph.leafMeasure {P S L : Type} [DecidableEq P] [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) (r : P) (active : List (Fin graph.size))
    (x : Fin graph.size) : Nat :=
  (graph.reachFrom (graph.leafSuccs r active) [x]).toFinset.card

/-- Without silent cycles, the leaf measure decreases along the successors of an active silent
node. -/
private theorem RecGlobalType.Graph.leafMeasure_lt {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {x y : Fin graph.size}
    (hacyc : ¬ RecGlobalType.Graph.Reach (graph.silentSuccs r (graph.activeNodes r))
      (graph.silentSuccs r (graph.activeNodes r) x) x)
    (hact : graph.activeSilentB r (graph.activeNodes r) x = true) (hy : y ∈ graph.succs x) :
    graph.leafMeasure r (graph.activeNodes r) y < graph.leafMeasure r (graph.activeNodes r) x := by
  have hxy : y ∈ graph.leafSuccs r (graph.activeNodes r) x :=
    RecGlobalType.Graph.mem_leafSuccs.2 ⟨hact, hy⟩
  have hxa : x ∈ graph.activeNodes r := by
    unfold RecGlobalType.Graph.activeSilentB at hact
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hact
    exact hact.1
  unfold RecGlobalType.Graph.leafMeasure
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · simp only [List.mem_toFinset, RecGlobalType.Graph.mem_reachFrom]
      exact .base List.mem_cons_self
    · simp only [List.mem_toFinset, RecGlobalType.Graph.mem_reachFrom]
      intro hyx
      by_cases hya : y ∈ graph.activeNodes r
      · have hs := RecGlobalType.Graph.reach_silent_of_leaf hyx hxa
        have hy' : y ∈ graph.silentSuccs r (graph.activeNodes r) x := by
          unfold RecGlobalType.Graph.activeSilentB at hact
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hact
          exact RecGlobalType.Graph.mem_silentSuccs.2 ⟨hact, hy, hya⟩
        exact hacyc (RecGlobalType.Graph.reach_iff_exists.2 ⟨y, hy', hs⟩)
      · rcases RecGlobalType.Graph.Reach.cases_single hyx with rfl | h2
        · exact hya hxa
        · have hnil : graph.leafSuccs r (graph.activeNodes r) y = [] := by
            unfold RecGlobalType.Graph.leafSuccs RecGlobalType.Graph.activeSilentB
            simp [hya]
          rw [hnil] at h2
          obtain ⟨w, hw, -⟩ := RecGlobalType.Graph.reach_iff_exists.1 h2
          simp at hw
  · intro w hw
    simp only [List.mem_toFinset, RecGlobalType.Graph.mem_reachFrom] at hw ⊢
    exact RecGlobalType.Graph.Reach.trans (.step (.base List.mem_cons_self) hxy) hw

/-- Leaf paths are successor paths. -/
private theorem RecGlobalType.Graph.reach_succs_of_leaf {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {x y : Fin graph.size} (h : RecGlobalType.Graph.Reach (graph.leafSuccs r active) [x] y) :
    RecGlobalType.Graph.Reach graph.succs [x] y := by
  induction h with
  | base hx => exact .base hx
  | step _ huv ih => exact .step ih (RecGlobalType.Graph.mem_leafSuccs.1 huv).2

/-- Without silent cycles at reachable nodes, every reachable active silent node bisimilar to a
closed, guarded, label-valid type has a leaf. -/
private theorem RecGlobalType.Graph.leaves_ne_nil {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P}
    (hacyc : ∀ x, RecGlobalType.Graph.Reach graph.succs [graph.root] x →
      graph.activeSilentB r (graph.activeNodes r) x = true →
      ¬ RecGlobalType.Graph.Reach (graph.silentSuccs r (graph.activeNodes r))
        (graph.silentSuccs r (graph.activeNodes r) x) x) :
    ∀ n x, graph.leafMeasure r (graph.activeNodes r) x = n →
      RecGlobalType.Graph.Reach graph.succs [graph.root] x → ∀ t : RecGlobalType P S L,
      t.Good → t.LabelsValid → graph.Sim t x →
      graph.activeSilentB r (graph.activeNodes r) x = true →
      graph.leaves r (graph.activeNodes r) x ≠ [] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hx t hgood hlv hs hact
    have hsil : graph.silentB r x = true := by
      unfold RecGlobalType.Graph.activeSilentB at hact
      simp only [Bool.and_eq_true] at hact
      exact hact.2
    obtain ⟨y, hy⟩ : ∃ y, y ∈ graph.succs x := by
      rcases RecGlobalType.Graph.sim_head hgood.1 hgood.2 hs with ⟨-, h2⟩ |
        ⟨p, q, u, t', x', -, h2, -⟩ | ⟨p, q, bs, targets, h1, h2, hfw, -⟩
      · rcases RecGlobalType.Graph.silentB_iff.1 hsil with ⟨_, _, _, _, h3, -⟩ |
          ⟨_, _, _, h3, -⟩ <;> rw [h2] at h3 <;> cases h3
      · exact ⟨x', RecGlobalType.Graph.mem_succs.2 (Or.inl ⟨_, _, _, h2⟩)⟩
      · have hlv' := RecGlobalType.labelsValid_hnf hlv
        rw [h1] at hlv'
        cases hlv' with
        | choice hne _ =>
          obtain ⟨l, v, hv⟩ := RecGlobalType.Branches.exists_lookup_of_ne_nil hne
          obtain ⟨x_l, hxl, -⟩ := hfw l v hv
          exact ⟨x_l, RecGlobalType.Graph.mem_succs.2 (Or.inr ⟨_, _, _, _, h2, hxl⟩)⟩
    have hyl : y ∈ graph.leafSuccs r (graph.activeNodes r) x :=
      RecGlobalType.Graph.mem_leafSuccs.2 ⟨hact, hy⟩
    intro hnil
    by_cases hacty : graph.activeSilentB r (graph.activeNodes r) y = true
    · obtain ⟨t', htt, hs'⟩ := RecGlobalType.Graph.sim_succ_rev hs hy
      obtain ⟨obs, he⟩ := htt.obsEdge
      have hne := ih _ (by rw [← hn]
                           exact RecGlobalType.Graph.leafMeasure_lt (hacyc x hx hact) hact hy)
        y rfl (.step hx hy) t' (hgood.obsEdge he) (RecGlobalType.labelsValid_obsEdge hlv he) hs'
        hacty
      obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil hne
      have hwm : w ∈ graph.leaves r (graph.activeNodes r) y := hw ▸ List.mem_cons_self
      obtain ⟨hw1, hw2⟩ := RecGlobalType.Graph.mem_leaves.1 hwm
      have hwx : w ∈ graph.leaves r (graph.activeNodes r) x :=
        RecGlobalType.Graph.mem_leaves.2
          ⟨RecGlobalType.Graph.Reach.trans (.step (.base List.mem_cons_self) hyl) hw1, hw2⟩
      rw [hnil] at hwx
      exact List.not_mem_nil hwx
    · have hyx : y ∈ graph.leaves r (graph.activeNodes r) x :=
        RecGlobalType.Graph.mem_leaves.2 ⟨.step (.base List.mem_cons_self) hyl,
          by simpa using hacty⟩
      rw [hnil] at hyx
      exact List.not_mem_nil hyx

/-- Projections are carried along leaf paths to bisimilar continuations. -/
private theorem RecGlobalType.Graph.projects_leaf {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P} {x y : Fin graph.size}
    (h : RecGlobalType.Graph.Reach (graph.leafSuccs r (graph.activeNodes r)) [x] y)
    {t : RecGlobalType P S L} {T : RecLocalType P S L} (hgood : t.Good) (hs : graph.Sim t x)
    (hp : RecGlobalType.Projects r t T) :
    ∃ t', RecGlobalType.obsLTS.CanReach t t' ∧ graph.Sim t' y ∧
      RecGlobalType.Projects r t' T := by
  induction h with
  | base hx =>
    rw [List.mem_singleton.1 hx]
    exact ⟨t, _root_.Cslib.LTS.CanReach.refl _ t, hs, hp⟩
  | @step u v _ huv ih =>
    obtain ⟨tu, htu, hsu, hpu⟩ := ih
    obtain ⟨hact, hv⟩ := RecGlobalType.Graph.mem_leafSuccs.1 huv
    have hsil : graph.silentB r u = true := by
      unfold RecGlobalType.Graph.activeSilentB at hact
      simp only [Bool.and_eq_true] at hact
      exact hact.2
    have hgu := RecGlobalType.Good.canReach hgood htu
    obtain ⟨tv, hsucc, hsv⟩ := RecGlobalType.Graph.sim_succ_rev hsu hv
    refine ⟨tv, RecGlobalType.canReach_succ htu hsucc, hsv, ?_⟩
    rcases RecGlobalType.Graph.silentB_iff.1 hsil with ⟨p, q, w, n, hh, hrp, hrq⟩ |
      ⟨p, q, ts, hh, hrp, hrq⟩ <;>
    rcases RecGlobalType.Graph.sim_head hgu.1 hgu.2 hsu with ⟨h1, h2⟩ |
      ⟨p', q', w', n', x', h1, h2, -⟩ | ⟨p', q', bs, ts', h1, h2, -⟩ <;> rw [hh] at h2 <;>
      simp only [Option.some.injEq, reduceCtorEq, RecType.Node.act.injEq,
        RecType.Node.choice.injEq, Prod.mk.injEq, and_assoc] at h2
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
      rcases hsucc with ⟨_, _, _, hs'⟩ | ⟨_, _, _, _, hs', _⟩ <;> rw [h1] at hs'
      · simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc] at hs'
        obtain ⟨-, -, -, rfl⟩ := hs'
        exact RecGlobalType.projects_silentMsg' hpu h1 hrp hrq
      · cases hs'
    · obtain ⟨rfl, rfl, rfl⟩ := h2
      rcases hsucc with ⟨_, _, _, hs'⟩ | ⟨_, _, _, l, hs', hl⟩ <;> rw [h1] at hs'
      · cases hs'
      · simp only [RecType.choice.injEq, Prod.mk.injEq, and_assoc] at hs'
        obtain ⟨-, -, rfl⟩ := hs'
        exact RecGlobalType.projects_silentChoice' hpu h1 hrp hrq hl

/-- Projections are carried from a reachable node to its representative leaf. -/
private theorem RecGlobalType.Graph.projects_rep {P S L : Type} [DecidableEq P]
    [DecidableEq L] {graph : RecGlobalType.Graph P S L} {r : P}
    (hacyc : ∀ x, RecGlobalType.Graph.Reach graph.succs [graph.root] x →
      graph.activeSilentB r (graph.activeNodes r) x = true →
      ¬ RecGlobalType.Graph.Reach (graph.silentSuccs r (graph.activeNodes r))
        (graph.silentSuccs r (graph.activeNodes r) x) x)
    {x : Fin graph.size} (hx : RecGlobalType.Graph.Reach graph.succs [graph.root] x)
    {t : RecGlobalType P S L} {T : RecLocalType P S L} (hgood : t.Good) (hlv : t.LabelsValid)
    (hs : graph.Sim t x) (hp : RecGlobalType.Projects r t T) :
    ∃ t', RecGlobalType.obsLTS.CanReach t t' ∧ graph.Sim t' (graph.rep r (graph.activeNodes r) x) ∧
      RecGlobalType.Projects r t' T ∧
      graph.activeSilentB r (graph.activeNodes r) (graph.rep r (graph.activeNodes r) x) = false ∧
      RecGlobalType.Graph.Reach graph.succs [graph.root] (graph.rep r (graph.activeNodes r) x) := by
  by_cases hact : graph.activeSilentB r (graph.activeNodes r) x = true
  · have hne := RecGlobalType.Graph.leaves_ne_nil hacyc _ x rfl hx t hgood hlv hs hact
    obtain ⟨hw1, hw2⟩ := RecGlobalType.Graph.mem_leaves.1
      (RecGlobalType.Graph.rep_mem_leaves hne)
    obtain ⟨t', ht', hs', hp'⟩ := RecGlobalType.Graph.projects_leaf hw1 hgood hs hp
    exact ⟨t', ht', hs', hp', hw2, RecGlobalType.Graph.Reach.trans hx
      (RecGlobalType.Graph.reach_succs_of_leaf hw1)⟩
  · have hact' : graph.activeSilentB r (graph.activeNodes r) x = false := by simpa using hact
    rw [RecGlobalType.Graph.rep_of_not_activeSilent hact']
    exact ⟨t, _root_.Cslib.LTS.CanReach.refl _ t, hs, hp, hact', hx⟩

/-- The local node of a node at which `r` is dormant. -/
private theorem RecGlobalType.Graph.localNode_of_not_mem {P S L : Type} [DecidableEq P]
    {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {x : Fin graph.size} (hx : x ∉ active) : graph.localNode r active x = some .end := by
  unfold RecGlobalType.Graph.localNode
  simp [hx]

/-- The local node of an active node sending from `r`. -/
private theorem RecGlobalType.Graph.localNode_send {P S L : Type} [DecidableEq P]
    {graph : RecGlobalType.Graph P S L} {r q : P} {u : S} {active : List (Fin graph.size)}
    {x n : Fin graph.size} (hx : x ∈ active) (hh : graph.head x = some (.msg r q u n))
    (hq : q ≠ r) : graph.localNode r active x = some (.send q u n) := by
  unfold RecGlobalType.Graph.localNode
  simp [hx, hh, hq]

/-- The local node of an active node received by `r`. -/
private theorem RecGlobalType.Graph.localNode_recv {P S L : Type} [DecidableEq P]
    {graph : RecGlobalType.Graph P S L} {r p : P} {u : S} {active : List (Fin graph.size)}
    {x n : Fin graph.size} (hx : x ∈ active) (hh : graph.head x = some (.msg p r u n))
    (hp : p ≠ r) : graph.localNode r active x = some (.recv p u n) := by
  unfold RecGlobalType.Graph.localNode
  simp [hx, hh, Ne.symm hp]

/-- The local node of an active node choosing at `r`. -/
private theorem RecGlobalType.Graph.localNode_select {P S L : Type} [DecidableEq P]
    {graph : RecGlobalType.Graph P S L} {r q : P} {active : List (Fin graph.size)}
    {x : Fin graph.size} {ts : List (L × Fin graph.size)} (hx : x ∈ active)
    (hh : graph.head x = some (RecGlobalType.Node.choice r q ts)) (hq : q ≠ r) :
    graph.localNode r active x = some (.select q ts) := by
  unfold RecGlobalType.Graph.localNode
  simp [hx, hh, hq]

/-- The local node of an active node offering a choice to `r`. -/
private theorem RecGlobalType.Graph.localNode_branch {P S L : Type} [DecidableEq P]
    {graph : RecGlobalType.Graph P S L} {r p : P} {active : List (Fin graph.size)}
    {x : Fin graph.size} {ts : List (L × Fin graph.size)} (hx : x ∈ active)
    (hh : graph.head x = some (RecGlobalType.Node.choice p r ts)) (hp : p ≠ r) :
    graph.localNode r active x = some (.branch p ts) := by
  unfold RecGlobalType.Graph.localNode
  simp [hx, hh, Ne.symm hp]

/-- The member at a node read back from an empty stack. -/
private theorem RecGlobalType.Graph.rbMem_root {P S L : Type} [DecidableEq P] [DecidableEq L]
    (graph : RecGlobalType.Graph P S L) (r : P) (active : List (Fin graph.size))
    (z : Fin graph.size) :
    RecGlobalType.Graph.RBMem graph r active z (graph.readback r active (graph.size + 1) [] z) := by
  have h := RecGlobalType.Graph.RBMem.mk (graph := graph) (r := r) (active := active)
    (fuel := graph.size + 1) (stk := []) (env := []) (z := z) List.nodup_nil rfl (by simp)
    (fun i hi => absurd hi (by simp))
  rwa [RecLocalType.envSubst_nil _ 0
    (RecGlobalType.Graph.readback_closedAt graph r active (graph.size + 1) [] z)] at h

/-- Soundness on a bisimilar graph: if the graph passes the three checks of `project?`, the
readback from the representative of its root is a projection. -/
private theorem RecGlobalType.Graph.sound_aux {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {G : RecGlobalType P S L} {r : P} (graph : RecGlobalType.Graph P S L)
    (hG : G.Good) (hl : G.LabelsValid) (hs0 : graph.Sim G graph.root)
    (hself : ∀ x, RecGlobalType.Graph.Reach graph.succs [graph.root] x →
      graph.selfB r x = false)
    (hprod : graph.productiveB r = true) (hmerge : graph.mergeB r = true) :
    RecGlobalType.Projects r G (graph.readback r (graph.activeNodes r) (graph.size + 1) []
      (graph.rep r (graph.activeNodes r) graph.root)) := by
  have hacyc : ∀ x, RecGlobalType.Graph.Reach graph.succs [graph.root] x →
      graph.activeSilentB r (graph.activeNodes r) x = true →
      ¬ RecGlobalType.Graph.Reach (graph.silentSuccs r (graph.activeNodes r))
        (graph.silentSuccs r (graph.activeNodes r) x) x := by
    intro x hx hact
    unfold RecGlobalType.Graph.activeSilentB at hact
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hact
    exact (RecGlobalType.Graph.productiveB_spec graph r).1 hprod x hx hact.1 hact.2
  obtain ⟨seen, hseen, hpairs⟩ : ∃ seen : List (Fin graph.size × Fin graph.size),
      (∀ p ∈ seen, ∃ next, graph.localPairCheck r (graph.activeNodes r) p.1 p.2 = some next ∧
        ∀ q ∈ next, q ∈ seen) ∧
      ∀ x, RecGlobalType.Graph.Reach graph.succs [graph.root] x →
        graph.activeSilentB r (graph.activeNodes r) x = true →
        ∀ y ∈ graph.leaves r (graph.activeNodes r) x,
          (graph.rep r (graph.activeNodes r) x, y) ∈ seen := by
    simp only [RecGlobalType.Graph.mergeB] at hmerge
    obtain ⟨seen, h1, h2⟩ := RecGlobalType.Graph.localExplore_sound graph _ _ _ [] hmerge
      (by simp)
    refine ⟨seen, h1, fun x hx hact y hy => h2 _ (Or.inr ?_)⟩
    refine List.mem_flatMap.2 ⟨x, (RecGlobalType.Graph.mem_reachFrom _ _ _ _).2 hx, ?_⟩
    simp only [hact, ↓reduceIte]
    exact List.mem_map.2 ⟨y, hy, rfl⟩
  have hleaves := RecGlobalType.Graph.leaves_ne_nil hacyc
  have hrepsucc : ∀ x y (t : RecGlobalType P S L),
      RecGlobalType.Graph.Reach graph.succs [graph.root] x →
      graph.activeSilentB r (graph.activeNodes r) x = true → y ∈ graph.succs x → t.Good →
      t.LabelsValid → graph.Sim t y →
      graph.rep r (graph.activeNodes r) y ∈ graph.leaves r (graph.activeNodes r) x := by
    intro x y t hx hact hy hgood hlv hs
    have hyl : y ∈ graph.leafSuccs r (graph.activeNodes r) x :=
      RecGlobalType.Graph.mem_leafSuccs.2 ⟨hact, hy⟩
    by_cases hacty : graph.activeSilentB r (graph.activeNodes r) y = true
    · have hne := hleaves _ y rfl (.step hx hy) t hgood hlv hs hacty
      obtain ⟨hw1, hw2⟩ := RecGlobalType.Graph.mem_leaves.1
        (RecGlobalType.Graph.rep_mem_leaves hne)
      exact RecGlobalType.Graph.mem_leaves.2
        ⟨RecGlobalType.Graph.Reach.trans (.step (.base List.mem_cons_self) hyl) hw1, hw2⟩
    · have hacty' : graph.activeSilentB r (graph.activeNodes r) y = false := by
        simpa using hacty
      rw [RecGlobalType.Graph.rep_of_not_activeSilent hacty']
      exact RecGlobalType.Graph.mem_leaves.2 ⟨.step (.base List.mem_cons_self) hyl, hacty'⟩
  let R : RecGlobalType P S L → RecLocalType P S L → Prop := fun t T' =>
    t.Good ∧ t.LabelsValid ∧ ∃ x, RecGlobalType.Graph.Reach graph.succs [graph.root] x ∧
      graph.Sim t x ∧ ∃ a, RecGlobalType.Graph.RBMem graph r (graph.activeNodes r)
        (graph.rep r (graph.activeNodes r) x) a ∧ a.TreeEq T'
  have main : ∀ n x, graph.leafMeasure r (graph.activeNodes r) x = n →
      RecGlobalType.Graph.Reach graph.succs [graph.root] x → ∀ t : RecGlobalType P S L,
      t.Good → t.LabelsValid → graph.Sim t x → ∀ a T',
      RecGlobalType.Graph.RBMem graph r (graph.activeNodes r)
        (graph.rep r (graph.activeNodes r) x) a → a.TreeEq T' →
      RecGlobalType.ProjLeaf R r t T' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hn hx t hgood hlv hs a T' ha haT
      by_cases hact : graph.activeSilentB r (graph.activeNodes r) x = true
      · have hxa : x ∈ graph.activeNodes r ∧ graph.silentB r x = true := by
          unfold RecGlobalType.Graph.activeSilentB at hact
          simpa [List.contains_iff_mem] using hact
        have hnd : ¬ t.Dormant r := fun hd =>
          (RecGlobalType.Graph.dormant_iff hgood hs r).1 hd hxa.1
        have step : ∀ (y : Fin graph.size) (t' : RecGlobalType P S L), y ∈ graph.succs x →
            t'.Good → t'.LabelsValid → graph.Sim t' y → RecGlobalType.ProjLeaf R r t' T' := by
          intro y t' hy hgood' hlv' hs'
          have hrep := hrepsucc x y t' hx hact hy hgood' hlv' hs'
          have hb0 := RecGlobalType.Graph.rbMem_root graph r (graph.activeNodes r)
            (graph.rep r (graph.activeNodes r) y)
          have hab := RecGlobalType.Graph.rbMem_treeEq seen hseen ha hb0
            (Or.inr (hpairs x hx hact _ hrep))
          exact ih _ (by rw [← hn]
                         exact RecGlobalType.Graph.leafMeasure_lt (hacyc x hx hact) hact hy)
            y rfl (.step hx hy) t' hgood' hlv' hs' _ T' hb0
            (RecType.TreeEq.trans (RecType.TreeEq.symm hab) haT)
        rcases RecGlobalType.Graph.sim_head hgood.1 hgood.2 hs with ⟨-, h2⟩ |
          ⟨p, q, u, t', x', h1, h2, hs'⟩ | ⟨p, q, bs, targets, h1, h2, hfw, -⟩
        · exfalso
          rcases RecGlobalType.Graph.silentB_iff.1 hxa.2 with ⟨_, _, _, _, h3, -⟩ |
            ⟨_, _, _, h3, -⟩ <;> rw [h2] at h3 <;> cases h3
        · obtain ⟨hp, hq⟩ : r ≠ p ∧ r ≠ q := by
            rcases RecGlobalType.Graph.silentB_iff.1 hxa.2 with ⟨_, _, _, _, h3, hp, hq⟩ |
              ⟨_, _, _, h3, -⟩ <;> rw [h2] at h3
            · simp only [Option.some.injEq, RecType.Node.act.injEq, Prod.mk.injEq, and_assoc] at h3
              obtain ⟨rfl, rfl, -, -⟩ := h3
              exact ⟨hp, hq⟩
            · cases h3
          have he : RecType.ObsEdge t (.msg p q u) t' := .act h1
          exact .silentMsg h1 hp hq hnd
            (step x' t' (RecGlobalType.Graph.mem_succs.2 (Or.inl ⟨_, _, _, h2⟩))
              (hgood.obsEdge he) (RecGlobalType.labelsValid_obsEdge hlv he) hs')
        · obtain ⟨hp, hq⟩ : r ≠ p ∧ r ≠ q := by
            rcases RecGlobalType.Graph.silentB_iff.1 hxa.2 with ⟨_, _, _, _, h3, -⟩ |
              ⟨_, _, _, h3, hp, hq⟩ <;> rw [h2] at h3
            · cases h3
            · simp only [Option.some.injEq, RecType.Node.choice.injEq, Prod.mk.injEq,
                and_assoc] at h3
              obtain ⟨rfl, rfl, -⟩ := h3
              exact ⟨hp, hq⟩
          have hlvh := RecGlobalType.labelsValid_hnf hlv
          rw [h1] at hlvh
          obtain ⟨hne, hbv⟩ : bs ≠ .nil ∧ bs.LabelsValid := by
            cases hlvh with
            | choice hne hb => exact ⟨hne, hb⟩
          refine .silentChoice h1 hp hq hnd hne fun l t_l hm => ?_
          have hv := RecGlobalType.Branches.lookup_of_mem_entries _ _ _ hbv hm
          obtain ⟨x_l, hxl, hs'⟩ := hfw l t_l hv
          have he : RecType.ObsEdge t (RecGlobalType.Obs.choice p q l) t_l := .choice h1 hv
          exact step x_l t_l (RecGlobalType.Graph.mem_succs.2 (Or.inr ⟨_, _, _, _, h2, hxl⟩))
            (hgood.obsEdge he) (RecGlobalType.labelsValid_obsEdge hlv he) hs'
      · have hact' : graph.activeSilentB r (graph.activeNodes r) x = false := by
          simpa using hact
        rw [RecGlobalType.Graph.rep_of_not_activeSilent hact'] at ha
        by_cases hxa : x ∈ graph.activeNodes r
        · have hsil : graph.silentB r x = false := by
            unfold RecGlobalType.Graph.activeSilentB at hact'
            simpa [List.contains_iff_mem, hxa] using hact'
          have hsf := hself x hx
          rcases RecGlobalType.Graph.sim_head hgood.1 hgood.2 hs with ⟨-, h2⟩ |
            ⟨p, q, u, t', x', h1, h2, hs'⟩ | ⟨p, q, bs, targets, h1, h2, hfw, hbw⟩
          · exfalso
            obtain ⟨y, hy, hiy⟩ := (RecGlobalType.Graph.mem_activeNodes graph r x).1 hxa
            have hnil : graph.succs x = [] := by
              unfold RecGlobalType.Graph.succs
              simp [h2]
            rcases RecGlobalType.Graph.Reach.cases_single hy with rfl | h3
            · unfold RecGlobalType.Graph.involvedB at hiy
              simp [h2] at hiy
            · rw [hnil] at h3
              obtain ⟨w, hw, -⟩ := RecGlobalType.Graph.reach_iff_exists.1 h3
              exact List.not_mem_nil hw
          · have hpq : r = p ∨ r = q := by
              unfold RecGlobalType.Graph.silentB at hsil
              simp only [h2, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hsil
              exact hsil
            have hnself : ¬ (r = p ∧ r = q) := by
              unfold RecGlobalType.Graph.selfB at hsf
              simpa [h2] using hsf
            have he : RecType.ObsEdge t (.msg p q u) t' := .act h1
            have hy : x' ∈ graph.succs x :=
              RecGlobalType.Graph.mem_succs.2 (Or.inl ⟨_, _, _, h2⟩)
            by_cases hrp : r = p
            · subst hrp
              have hq : q ≠ r := fun hq => hnself ⟨rfl, hq.symm⟩
              obtain ⟨c, hc, hcm⟩ :=
                ha.hnf_send (RecGlobalType.Graph.localNode_send hxa h2 hq)
              obtain ⟨T'', hT'', hcT⟩ := RecLocalType.treeEq_send haT hc
              exact .send h1 hq hT'' ⟨hgood.obsEdge he, RecGlobalType.labelsValid_obsEdge hlv he,
                x', .step hx hy, hs', c, hcm, hcT⟩
            · have hrq : r = q := hpq.resolve_left hrp
              subst hrq
              have hp : p ≠ r := fun h => hrp h.symm
              obtain ⟨c, hc, hcm⟩ :=
                ha.hnf_recv (RecGlobalType.Graph.localNode_recv hxa h2 hp)
              obtain ⟨T'', hT'', hcT⟩ := RecLocalType.treeEq_recv haT hc
              exact .recv h1 hp hT'' ⟨hgood.obsEdge he, RecGlobalType.labelsValid_obsEdge hlv he,
                x', .step hx hy, hs', c, hcm, hcT⟩
          · have hpq : r = p ∨ r = q := by
              unfold RecGlobalType.Graph.silentB at hsil
              simp only [h2, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hsil
              exact hsil
            have hnself : ¬ (r = p ∧ r = q) := by
              unfold RecGlobalType.Graph.selfB at hsf
              simpa [h2] using hsf
            have hlabels : ∀ (bsa ts' : RecLocalType.Branches P S L),
                (∀ l, l ∈ bsa.labels ↔ l ∈ targets.map Prod.fst) →
                (∀ l, l ∈ bsa.labels ↔ l ∈ ts'.labels) →
                ∀ l, l ∈ bs.labels ↔ l ∈ ts'.labels := by
              intro bsa ts' hla hlab' l
              rw [← hlab' l, hla l, ← labelLookup_isSome_iff,
                RecGlobalType.Branches.mem_labels_iff]
              constructor
              · rintro ⟨v, hv⟩
                obtain ⟨x_l, hxl, -⟩ := hfw l v hv
                simp [hxl]
              · intro hsome
                obtain ⟨x_l, hxl⟩ := Option.isSome_iff_exists.1 hsome
                obtain ⟨v, hv, -⟩ := hbw l x_l hxl
                exact ⟨v, hv⟩
            by_cases hrp : r = p
            · subst hrp
              have hq : q ≠ r := fun hq => hnself ⟨rfl, hq.symm⟩
              obtain ⟨bsa, hbsa, hla, -, hcb⟩ :=
                ha.hnf_select (RecGlobalType.Graph.localNode_select hxa h2 hq)
              obtain ⟨ts', hT'', hlab', hcont'⟩ := RecLocalType.treeEq_select haT hbsa
              refine .select h1 hq hT'' (hlabels bsa ts' hla hlab') fun l t_l T_l hb hT => ?_
              obtain ⟨x_l, hxl, hs'⟩ := hfw l t_l hb
              obtain ⟨c, hc, hcm⟩ := hcb l x_l hxl
              have he : RecType.ObsEdge t (RecGlobalType.Obs.choice r q l) t_l := .choice h1 hb
              exact ⟨hgood.obsEdge he, RecGlobalType.labelsValid_obsEdge hlv he, x_l,
                .step hx (RecGlobalType.Graph.mem_succs.2 (Or.inr ⟨_, _, _, _, h2, hxl⟩)), hs', c,
                hcm, hcont' l c T_l hc hT⟩
            · have hrq : r = q := hpq.resolve_left hrp
              subst hrq
              have hp : p ≠ r := fun h => hrp h.symm
              obtain ⟨bsa, hbsa, hla, -, hcb⟩ :=
                ha.hnf_branch (RecGlobalType.Graph.localNode_branch hxa h2 hp)
              obtain ⟨ts', hT'', hlab', hcont'⟩ := RecLocalType.treeEq_branch haT hbsa
              refine .branch h1 hp hT'' (hlabels bsa ts' hla hlab') fun l t_l T_l hb hT => ?_
              obtain ⟨x_l, hxl, hs'⟩ := hfw l t_l hb
              obtain ⟨c, hc, hcm⟩ := hcb l x_l hxl
              have he : RecType.ObsEdge t (RecGlobalType.Obs.choice p r l) t_l := .choice h1 hb
              exact ⟨hgood.obsEdge he, RecGlobalType.labelsValid_obsEdge hlv he, x_l,
                .step hx (RecGlobalType.Graph.mem_succs.2 (Or.inr ⟨_, _, _, _, h2, hxl⟩)), hs', c,
                hcm, hcont' l c T_l hc hT⟩
        · have hd : t.Dormant r := (RecGlobalType.Graph.dormant_iff hgood hs r).2 hxa
          exact .dormant hd (RecLocalType.treeEq_end haT
            (ha.hnf_end (Or.inl (RecGlobalType.Graph.localNode_of_not_mem hxa))))
  refine ⟨R, ⟨hG, hl, graph.root, .base List.mem_cons_self, hs0, _,
    RecGlobalType.Graph.rbMem_root graph r _ _, RecType.TreeEq.refl _⟩, ?_⟩
  rintro t T' ⟨hgood, hlv, x, hx, hs, a, ha, haT⟩
  exact main _ x rfl hx t hgood hlv hs a T' ha haT

/-- Soundness: a computed projection is a projection. -/
theorem RecGlobalType.project?_sound {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {G : RecGlobalType P S L} {r : P} {T : RecLocalType P S L}
    (h : G.project? r = some T) : RecGlobalType.Projects r G T := by
  unfold RecGlobalType.project? at h
  split at h
  · rename_i hgate
    simp only [Bool.and_eq_true] at hgate
    obtain ⟨⟨hc, hg⟩, hlc⟩ := hgate
    have hl := (RecGlobalType.labelsCheck_iff G).1 hlc
    simp only at h
    split at h
    · rename_i hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨hself, hprod⟩, hmerge⟩ := hchk
      simp only [Option.some.injEq] at h
      subst h
      refine RecGlobalType.Graph.sound_aux G.resolve ⟨hc, hg⟩ hl
        (RecGlobalType.resolve_adequate hc hg) (fun x hx => ?_) hprod hmerge
      have := List.all_eq_true.1 hself x ((RecGlobalType.Graph.mem_reachFrom _ _ _ _).2 hx)
      simpa using this
    · cases h
  · cases h

/-- Successor positions keep the labels of the branch list. -/
private theorem RecGlobalType.branchTargets_fst {P S L : Type} :
    ∀ (start : Nat) (entries : List (L × RecGlobalType P S L)),
      (RecType.branchTargets start entries).map Prod.fst = entries.map Prod.fst
  | _, [] => rfl
  | start, (label, head) :: rest => by
    simp only [RecType.branchTargets, List.map_cons,
      RecGlobalType.branchTargets_fst (start + head.nodeCount) rest]

/-- The labels of a label-valid global branch list are distinct. -/
private theorem RecGlobalType.Branches.labels_nodup {P S L : Type} :
    ∀ {bs : RecGlobalType.Branches P S L}, bs.LabelsValid → bs.labels.Nodup
  | .nil, _ => List.nodup_nil
  | .cons _ _ _, .cons hl _ ht => by
    simp only [RecType.Branches.labels, RecType.Branches.entries,
      List.map_cons] at hl ⊢
    exact List.nodup_cons.2 ⟨hl, RecGlobalType.Branches.labels_nodup ht⟩

mutual
/-- The choice nodes of a label-valid type have distinct, nonempty target labels. -/
private theorem RecGlobalType.rawNodes_choice {P S L : Type} :
    ∀ (G : RecGlobalType P S L) (binders : List Nat) (start : Nat), G.LabelsValid →
      ∀ (p q : P) (ts : List (L × Nat)), RecGlobalType.Node.choice p q ts ∈
        G.rawNodes binders start → (ts.map Prod.fst).Nodup ∧ ts ≠ []
  | .end, _, _, _, _, _, _, h => by simp [RecType.rawNodes] at h
  | .msg _ _ _ n, binders, start, hl, p, q, ts, h => by
    simp only [RecType.rawNodes, List.mem_cons, reduceCtorEq, false_or] at h
    cases hl with
    | act hn => exact RecGlobalType.rawNodes_choice n binders (start + 1) hn p q ts h
  | .choice _ _ bs, binders, start, hl, p, q, ts, h => by
    simp only [RecType.rawNodes, List.mem_cons] at h
    cases hl with
    | choice hne hb =>
      rcases h with h | h
      · simp only [RecType.Node.choice.injEq, Prod.mk.injEq, and_assoc] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [RecGlobalType.branchTargets_fst]
        refine ⟨RecGlobalType.Branches.labels_nodup hb, fun h0 => hne ?_⟩
        have : (RecType.branchTargets (start + 1) bs.entries).map Prod.fst = [] := by
          rw [h0]
          rfl
        rw [RecGlobalType.branchTargets_fst] at this
        cases bs with
        | nil => rfl
        | cons _ _ _ => simp [RecType.Branches.entries] at this
      · exact RecGlobalType.Branches.rawNodes_choice bs binders (start + 1) hb p q ts h
  | .mu b, binders, start, hl, p, q, ts, h => by
    simp only [RecType.rawNodes, List.mem_cons, reduceCtorEq, false_or] at h
    cases hl with
    | mu hb => exact RecGlobalType.rawNodes_choice b (start :: binders) (start + 1) hb p q ts h
  | .var _, _, _, _, _, _, _, h => by simp [RecType.rawNodes] at h

/-- The choice nodes of a label-valid branch list have distinct, nonempty target labels. -/
private theorem RecGlobalType.Branches.rawNodes_choice {P S L : Type} :
    ∀ (bs : RecGlobalType.Branches P S L) (binders : List Nat) (start : Nat), bs.LabelsValid →
      ∀ (p q : P) (ts : List (L × Nat)), RecGlobalType.Node.choice p q ts ∈
        bs.rawNodes binders start → (ts.map Prod.fst).Nodup ∧ ts ≠ []
  | .nil, _, _, _, _, _, _, h => by simp [RecType.Branches.rawNodes] at h
  | .cons _ hd tl, binders, start, hb, p, q, ts, h => by
    simp only [RecType.Branches.rawNodes, List.mem_append] at h
    cases hb with
    | cons _ hh ht =>
      rcases h with h | h
      · exact RecGlobalType.rawNodes_choice hd binders start hh p q ts h
      · exact RecGlobalType.Branches.rawNodes_choice tl binders (start + hd.nodeCount) ht p q ts h
end

/-- Relabelling the targets keeps their labels. -/
private theorem map_fst_relabel {L α β : Type} (g : L × α → β) :
    ∀ ts : List (L × α), (ts.map fun e => (e.1, g e)).map Prod.fst = ts.map Prod.fst
  | [] => rfl
  | e :: rest => by
    simp only [List.map_cons, map_fst_relabel g rest]

/-- A choice node of a binding graph comes from a choice node of the raw node list. -/
private theorem RecGlobalType.resolve_node_choice {P S L : Type} {G : RecGlobalType P S L}
    {y : Fin G.resolve.size} {p q : P} {targets : List (L × Fin G.resolve.size)}
    (h : G.resolve.node y = RecGlobalType.Node.choice p q targets) :
    ∃ ts : List (L × Nat), RecGlobalType.Node.choice p q ts ∈ G.rawNodes [] 0 ∧
      targets.map Prod.fst = ts.map Prod.fst := by
  simp only [RecType.resolve] at h
  generalize hraw : (G.rawNodes [] 0)[y.val]? = n at h
  cases n with
  | none => simp [RecGlobalType.Node.map] at h
  | some m =>
    cases m with
    | choice hd' ts =>
      obtain ⟨p', q'⟩ := hd'
      simp only [Option.getD_some, RecGlobalType.Node.map] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨ts, List.mem_of_getElem? hraw, map_fst_relabel _ ts⟩
    | _ => simp [RecGlobalType.Node.map] at h

/-- Following aliases ends at a node of the graph. -/
private theorem RecGlobalType.Graph.follow_choice {P S L : Type}
    {graph : RecGlobalType.Graph P S L} :
    ∀ (fuel : Nat) (x : Fin graph.size) {p q : P} {targets : List (L × Fin graph.size)},
      graph.follow fuel x = some (RecGlobalType.Node.choice p q targets) → ∃ y, graph.node y =
          RecGlobalType.Node.choice p q targets
  | 0, _, _, _, _, h => by simp [RecType.Graph.follow] at h
  | fuel + 1, x, p, q, targets, h => by
    simp only [RecType.Graph.follow] at h
    cases hn : graph.node x with
    | «alias» t =>
      rw [hn] at h
      exact RecGlobalType.Graph.follow_choice fuel t h
    | choice hd' ts' =>
      obtain ⟨p', q'⟩ := hd'
      rw [hn] at h
      simp only [Option.some.injEq, RecType.Node.choice.injEq, Prod.mk.injEq, and_assoc] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨x, hn⟩
    | «end» =>
      rw [hn] at h
      simp at h
    | act =>
      rw [hn] at h
      simp at h

/-- The choice heads of the binding graph of a label-valid type have distinct, nonempty target
labels. -/
private theorem RecGlobalType.resolve_head_choice {P S L : Type} {G : RecGlobalType P S L}
    (hl : G.LabelsValid) {x : Fin G.resolve.size} {p q : P}
    {targets : List (L × Fin G.resolve.size)}
    (h : G.resolve.head x = some (RecGlobalType.Node.choice p q targets)) :
    (targets.map Prod.fst).Nodup ∧ targets ≠ [] := by
  obtain ⟨y, hy⟩ := RecGlobalType.Graph.follow_choice _ x h
  obtain ⟨ts, hmem, hfst⟩ := RecGlobalType.resolve_node_choice hy
  obtain ⟨hnd, hne⟩ := RecGlobalType.rawNodes_choice G [] 0 hl p q ts hmem
  refine ⟨hfst ▸ hnd, fun h0 => hne ?_⟩
  rw [h0] at hfst
  simpa using hfst.symm

/-- A label of a list with distinct labels finds its entry. -/
private theorem labelLookup_of_mem {L α : Type} [DecidableEq L] {l : L} {a : α} :
    ∀ {entries : List (L × α)}, (entries.map Prod.fst).Nodup → (l, a) ∈ entries →
      List.lookup l entries = some a
  | [], _, h => by simp at h
  | (l0, a0) :: rest, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · have hl : l ≠ l0 := fun hl => hnd.1 (hl ▸ List.mem_map.2 ⟨(l, a), h, rfl⟩)
      simp only [lookup_cons_ite', hl, ↓reduceIte]
      exact labelLookup_of_mem hnd.2 h

/-- Pairs found by `RecType.Graph.labelPairs` are the successors of one label in both lists. -/
private theorem mem_labelPairs {L α β : Type} [DecidableEq L] {entries : List (L × α)}
    {entries' : List (L × β)} {a : α} {b : β} (h : (a, b) ∈
        RecType.Graph.labelPairs entries entries') :
    ∃ l, List.lookup l entries = some a ∧ List.lookup l entries' = some b := by
  unfold RecType.Graph.labelPairs at h
  obtain ⟨⟨l, a'⟩, -, he⟩ := List.mem_filterMap.1 h
  refine ⟨l, ?_⟩
  revert he
  cases List.lookup l entries <;> cases List.lookup l entries' <;> simp

/-- `RecType.Graph.sameLabels` holds when the label sets agree. -/
private theorem sameLabels_of_iff {L α β : Type} [DecidableEq L] {entries : List (L × α)}
    {entries' : List (L × β)} (h : ∀ l, l ∈ entries.map Prod.fst ↔ l ∈ entries'.map Prod.fst) :
    RecType.Graph.sameLabels entries entries' = true := by
  simp only [RecType.Graph.sameLabels, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · exact (labelLookup_isSome_iff _ _).2 ((h e.1).1 (List.mem_map.2 ⟨e, he, rfl⟩))
  · exact (labelLookup_isSome_iff _ _).2 ((h e.1).2 (List.mem_map.2 ⟨e, he, rfl⟩))

/-- A choice node has one successor per target. -/
private theorem RecGlobalType.Graph.length_succs_choice {P S L : Type} [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {x : Fin graph.size} {p q : P}
    {ts : List (L × Fin graph.size)} (h : graph.head x = some (RecGlobalType.Node.choice p q ts)) :
    (graph.succs x).length = ts.length := by
  unfold RecGlobalType.Graph.succs
  rw [h]
  simp only
  have key : ∀ l2 : List (L × Fin graph.size), (∀ e ∈ l2, e ∈ ts) →
      (l2.filterMap fun entry => List.lookup entry.1 ts).length = l2.length := by
    intro l2
    induction l2 with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro hsub
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((labelLookup_isSome_iff e.1 ts).2
        (List.mem_map.2 ⟨e, hsub e List.mem_cons_self, rfl⟩))
      rw [List.filterMap_cons, hv]
      simp only [List.length_cons]
      rw [ih fun e' he' => hsub e' (List.mem_cons_of_mem _ he')]
  exact key ts fun _ he => he

/-- A message node has one successor. -/
private theorem RecGlobalType.Graph.length_succs_msg {P S L : Type} [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {x y : Fin graph.size} {p q : P} {u : S}
    (h : graph.head x = some (.msg p q u y)) : (graph.succs x).length = 1 := by
  unfold RecGlobalType.Graph.succs
  rw [h]
  rfl

/-- Reachability continues along an observation edge. -/
private theorem RecGlobalType.canReach_obsEdge {P S L : Type} [DecidableEq L]
    {G G' G'' : RecGlobalType P S L} {obs : RecGlobalType.Obs P S L}
    (h : RecGlobalType.obsLTS.CanReach G G') (he : RecType.ObsEdge G' obs G'') :
    RecGlobalType.obsLTS.CanReach G G'' := by
  rcases RecGlobalType.obsEdge_cases he with rfl | hs
  · exact h
  · exact RecGlobalType.canReach_succ h hs

/-- Reachability is transitive. -/
private theorem RecGlobalType.canReach_trans' {P S L : Type} [DecidableEq L]
    {G G' G'' : RecGlobalType P S L} (h : RecGlobalType.obsLTS.CanReach G G')
    (h' : RecGlobalType.obsLTS.CanReach G' G'') : RecGlobalType.obsLTS.CanReach G G'' := by
  refine RecGlobalType.canReach_induction (fun X => RecGlobalType.obsLTS.CanReach G X) h
    (fun A B _ hA hAB => RecGlobalType.canReach_succ hA hAB) h'

/-- Completeness of the local exploration: pairs in a relation closed under successful head
checks are all accepted, given enough fuel. -/
private theorem RecGlobalType.Graph.localExplore_complete {P S L : Type}
    (graph : RecGlobalType.Graph P S L)
    (check : Fin graph.size → Fin graph.size → Option (List (Fin graph.size × Fin graph.size)))
    (Rel : Fin graph.size → Fin graph.size → Prop) (bound : Nat)
    (hRel : ∀ a b, Rel a b → ∃ next, check a b = some next ∧ next.length ≤ bound ∧
      ∀ p ∈ next, Rel p.1 p.2) :
    ∀ (fuel : Nat) (work seen : List (Fin graph.size × Fin graph.size)),
      (∀ p ∈ work, Rel p.1 p.2) →
      work.length + bound * (Finset.univ.filter
        (fun p : Fin graph.size × Fin graph.size => p ∉ seen)).card < fuel →
      graph.localExplore check fuel work seen = true
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _, _, _ => rfl
  | fuel + 1, (a, b) :: rest, seen, hwork, hfuel => by
    simp only [RecGlobalType.Graph.localExplore]
    split
    · apply RecGlobalType.Graph.localExplore_complete graph check Rel bound hRel fuel rest seen
        (fun p hp => hwork p (List.mem_cons_of_mem _ hp))
      simp only [List.length_cons] at hfuel
      omega
    · rename_i hcon
      have hnot : (a, b) ∉ seen := fun hm => hcon (List.contains_iff_mem.2 hm)
      obtain ⟨next, hnext, hlen, hrel⟩ := hRel a b (hwork (a, b) List.mem_cons_self)
      rw [hnext]
      have hmem : (a, b) ∈ Finset.univ.filter
          (fun p : Fin graph.size × Fin graph.size => p ∉ seen) := by simpa using hnot
      have hset : Finset.univ.filter
          (fun p : Fin graph.size × Fin graph.size => p ∉ (a, b) :: seen) =
          (Finset.univ.filter (fun p : Fin graph.size × Fin graph.size => p ∉ seen)).erase
            (a, b) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, List.mem_cons,
          not_or]
      have hcard : (Finset.univ.filter
          (fun p : Fin graph.size × Fin graph.size => p ∉ (a, b) :: seen)).card + 1 =
          (Finset.univ.filter (fun p : Fin graph.size × Fin graph.size => p ∉ seen)).card := by
        rw [hset, Finset.card_erase_add_one hmem]
      apply RecGlobalType.Graph.localExplore_complete graph check Rel bound hRel fuel
        (next ++ rest) ((a, b) :: seen) (fun p hp => by
          rcases List.mem_append.1 hp with hp | hp
          · exact hrel p hp
          · exact hwork p (List.mem_cons_of_mem _ hp))
      simp only [List.length_cons] at hfuel
      rw [List.length_append]
      rw [← hcard, Nat.mul_add, Nat.mul_one] at hfuel
      have := Nat.mul_le_mul_right 1 hlen
      omega

/-- At a leaf, the local node and the head of a projection of a bisimilar type agree. -/
private theorem RecGlobalType.Graph.leafCorr {P S L : Type} [DecidableEq P] [DecidableEq L]
    {graph : RecGlobalType.Graph P S L} {r : P} {a : Fin graph.size} {ta : RecGlobalType P S L}
    {Ta : RecLocalType P S L} (ha : graph.activeSilentB r (graph.activeNodes r) a = false)
    (hgood : ta.Good) (hs : graph.Sim ta a) (hp : RecGlobalType.Projects r ta Ta) :
    (graph.localNode r (graph.activeNodes r) a = some .end ∧ Ta.hnf = .end) ∨
    (∃ q u x ta' Ta', graph.localNode r (graph.activeNodes r) a = some (.send q u x) ∧
      graph.head a = some (.msg r q u x) ∧ Ta.hnf = .send q u Ta' ∧
      RecType.ObsEdge ta (.msg r q u) ta' ∧ graph.Sim ta' x ∧
      RecGlobalType.Projects r ta' Ta') ∨
    (∃ p u x ta' Ta', graph.localNode r (graph.activeNodes r) a = some (.recv p u x) ∧
      graph.head a = some (.msg p r u x) ∧ Ta.hnf = .recv p u Ta' ∧
      RecType.ObsEdge ta (.msg p r u) ta' ∧ graph.Sim ta' x ∧
      RecGlobalType.Projects r ta' Ta') ∨
    (∃ q ts tsA, graph.localNode r (graph.activeNodes r) a = some (.select q ts) ∧
      graph.head a = some (RecGlobalType.Node.choice r q ts) ∧ Ta.hnf = .select q tsA ∧
      (∀ l, l ∈ ts.map Prod.fst ↔ l ∈ tsA.labels) ∧
      ∀ l t1 TA_l, List.lookup l ts = some t1 → tsA.lookup l = some TA_l →
        ∃ t_l, RecType.ObsEdge ta (RecGlobalType.Obs.choice r q l) t_l ∧ graph.Sim t_l t1 ∧
          RecGlobalType.Projects r t_l TA_l) ∨
    (∃ p ts tsA, graph.localNode r (graph.activeNodes r) a = some (.branch p ts) ∧
      graph.head a = some (RecGlobalType.Node.choice p r ts) ∧ Ta.hnf = .branch p tsA ∧
      (∀ l, l ∈ ts.map Prod.fst ↔ l ∈ tsA.labels) ∧
      ∀ l t1 TA_l, List.lookup l ts = some t1 → tsA.lookup l = some TA_l →
        ∃ t_l, RecType.ObsEdge ta (RecGlobalType.Obs.choice p r l) t_l ∧ graph.Sim t_l t1 ∧
          RecGlobalType.Projects r t_l TA_l) := by
  obtain ⟨R, hRG, hR⟩ := hp
  have hpl := hR ta Ta hRG
  by_cases hxa : a ∈ graph.activeNodes r
  · have hsil : graph.silentB r a = false := by
      unfold RecGlobalType.Graph.activeSilentB at ha
      simpa [List.contains_iff_mem, hxa] using ha
    rcases RecGlobalType.Graph.sim_head hgood.1 hgood.2 hs with ⟨-, h2⟩ |
      ⟨p, q, u, ta', x', h1, h2, hs'⟩ | ⟨p, q, bs, targets, h1, h2, hfw, hbw⟩
    · exfalso
      obtain ⟨y, hy, hiy⟩ := (RecGlobalType.Graph.mem_activeNodes graph r a).1 hxa
      have hnil : graph.succs a = [] := by
        unfold RecGlobalType.Graph.succs
        simp [h2]
      rcases RecGlobalType.Graph.Reach.cases_single hy with rfl | h3
      · unfold RecGlobalType.Graph.involvedB at hiy
        simp [h2] at hiy
      · rw [hnil] at h3
        obtain ⟨w, hw, -⟩ := RecGlobalType.Graph.reach_iff_exists.1 h3
        exact List.not_mem_nil hw
    · have hpq : r = p ∨ r = q := by
        unfold RecGlobalType.Graph.silentB at hsil
        simp only [h2, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hsil
        exact hsil
      by_cases hrp : r = p
      · subst hrp
        have hq : q ≠ r := fun hq => by
          subst hq
          exact RecGlobalType.ProjLeaf.not_self' hpl (Or.inl ⟨u, ta', h1⟩)
        obtain ⟨T', hT, hRT⟩ := RecGlobalType.ProjLeaf.inv_send' hpl h1 hq
        exact Or.inr (Or.inl ⟨q, u, x', ta', T', RecGlobalType.Graph.localNode_send hxa h2 hq,
          h2, hT, .act h1, hs', R, hRT, hR⟩)
      · have hrq : r = q := hpq.resolve_left hrp
        subst hrq
        have hp : p ≠ r := fun h => hrp h.symm
        obtain ⟨T', hT, hRT⟩ := RecGlobalType.ProjLeaf.inv_recv' hpl h1 hp
        exact Or.inr (Or.inr (Or.inl ⟨p, u, x', ta', T',
          RecGlobalType.Graph.localNode_recv hxa h2 hp, h2, hT, .act h1, hs', R, hRT, hR⟩))
    · have hpq : r = p ∨ r = q := by
        unfold RecGlobalType.Graph.silentB at hsil
        simp only [h2, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hsil
        exact hsil
      have hlabels : ∀ (tsA : RecLocalType.Branches P S L),
          (∀ l, l ∈ bs.labels ↔ l ∈ tsA.labels) →
          ∀ l, l ∈ targets.map Prod.fst ↔ l ∈ tsA.labels := by
        intro tsA hl l
        rw [← hl l, ← labelLookup_isSome_iff, RecGlobalType.Branches.mem_labels_iff]
        constructor
        · intro hsome
          obtain ⟨x_l, hxl⟩ := Option.isSome_iff_exists.1 hsome
          obtain ⟨v, hv, -⟩ := hbw l x_l hxl
          exact ⟨v, hv⟩
        · rintro ⟨v, hv⟩
          obtain ⟨x_l, hxl, -⟩ := hfw l v hv
          simp [hxl]
      by_cases hrp : r = p
      · subst hrp
        have hq : q ≠ r := fun hq => by
          subst hq
          exact RecGlobalType.ProjLeaf.not_self' hpl (Or.inr ⟨bs, h1⟩)
        obtain ⟨tsA, hT, hl, hc⟩ := RecGlobalType.ProjLeaf.inv_select' hpl h1 hq
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨q, targets, tsA,
          RecGlobalType.Graph.localNode_select hxa h2 hq, h2, hT, hlabels tsA hl,
          fun l t1 TA_l h3 h4 => ?_⟩)))
        obtain ⟨G_l, hGl, hsl⟩ := hbw l t1 h3
        exact ⟨G_l, .choice h1 hGl, hsl, R, hc l G_l TA_l hGl h4, hR⟩
      · have hrq : r = q := hpq.resolve_left hrp
        subst hrq
        have hp : p ≠ r := fun h => hrp h.symm
        obtain ⟨tsA, hT, hl, hc⟩ := RecGlobalType.ProjLeaf.inv_branch' hpl h1 hp
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨p, targets, tsA,
          RecGlobalType.Graph.localNode_branch hxa h2 hp, h2, hT, hlabels tsA hl,
          fun l t1 TA_l h3 h4 => ?_⟩)))
        obtain ⟨G_l, hGl, hsl⟩ := hbw l t1 h3
        exact ⟨G_l, .choice h1 hGl, hsl, R, hc l G_l TA_l hGl h4, hR⟩
  · exact Or.inl ⟨RecGlobalType.Graph.localNode_of_not_mem hxa,
      RecGlobalType.ProjLeaf.inv_dormant' hpl ((RecGlobalType.Graph.dormant_iff hgood hs r).2 hxa)⟩

/-- Completeness of plain merging on a bisimilar graph of a projected type. -/
private theorem RecGlobalType.Graph.mergeB_complete {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {G : RecGlobalType P S L} {r : P}
    (graph : RecGlobalType.Graph P S L) (hG : G.Good) (hl : G.LabelsValid)
    (hs0 : graph.Sim G graph.root) (hprod : graph.productiveB r = true)
    {T : RecLocalType P S L} (h : RecGlobalType.Projects r G T) : graph.mergeB r = true := by
  have hacyc : ∀ x, RecGlobalType.Graph.Reach graph.succs [graph.root] x →
      graph.activeSilentB r (graph.activeNodes r) x = true →
      ¬ RecGlobalType.Graph.Reach (graph.silentSuccs r (graph.activeNodes r))
        (graph.silentSuccs r (graph.activeNodes r) x) x := by
    intro x hx hact
    unfold RecGlobalType.Graph.activeSilentB at hact
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hact
    exact (RecGlobalType.Graph.productiveB_spec graph r).1 hprod x hx hact.1 hact.2
  let Rel : Fin graph.size → Fin graph.size → Prop := fun a b =>
    ∃ (ta tb : RecGlobalType P S L) (Ta Tb : RecLocalType P S L),
      RecGlobalType.Graph.Reach graph.succs [graph.root] a ∧
      RecGlobalType.Graph.Reach graph.succs [graph.root] b ∧
      graph.activeSilentB r (graph.activeNodes r) a = false ∧
      graph.activeSilentB r (graph.activeNodes r) b = false ∧
      RecGlobalType.obsLTS.CanReach G ta ∧ RecGlobalType.obsLTS.CanReach G tb ∧
      graph.Sim ta a ∧ graph.Sim tb b ∧ RecGlobalType.Projects r ta Ta ∧
      RecGlobalType.Projects r tb Tb ∧ Ta.TreeEq Tb
  have hcont : ∀ (x y : Fin graph.size) (ta tb : RecGlobalType P S L) (Ta Tb : RecLocalType P S L),
      RecGlobalType.Graph.Reach graph.succs [graph.root] x →
      RecGlobalType.Graph.Reach graph.succs [graph.root] y →
      RecGlobalType.obsLTS.CanReach G ta → RecGlobalType.obsLTS.CanReach G tb →
      graph.Sim ta x → graph.Sim tb y → RecGlobalType.Projects r ta Ta →
      RecGlobalType.Projects r tb Tb → Ta.TreeEq Tb →
      Rel (graph.rep r (graph.activeNodes r) x) (graph.rep r (graph.activeNodes r) y) := by
    intro x y ta tb Ta Tb hx hy hta htb hsa hsb hpa hpb hT
    obtain ⟨ta', hta', hsa', hpa', hra, hxr⟩ := RecGlobalType.Graph.projects_rep hacyc hx
      (RecGlobalType.Good.canReach hG hta) (RecGlobalType.labelsValid_canReach hl hta) hsa hpa
    obtain ⟨tb', htb', hsb', hpb', hrb, hyr⟩ := RecGlobalType.Graph.projects_rep hacyc hy
      (RecGlobalType.Good.canReach hG htb) (RecGlobalType.labelsValid_canReach hl htb) hsb hpb
    exact ⟨ta', tb', Ta, Tb, hxr, hyr, hra, hrb, RecGlobalType.canReach_trans' hta hta',
      RecGlobalType.canReach_trans' htb htb', hsa', hsb', hpa', hpb', hT⟩
  have hclosed : ∀ a b, Rel a b → ∃ next,
      graph.localPairCheck r (graph.activeNodes r) a b = some next ∧
      next.length ≤ graph.maxOut graph.succs ∧ ∀ p ∈ next, Rel p.1 p.2 := by
    rintro a b ⟨ta, tb, Ta, Tb, hra, hrb, hsa, hsb, hta, htb, hsimA, hsimB, hpa, hpb, hT⟩
    have hga := RecGlobalType.Good.canReach hG hta
    have hgb := RecGlobalType.Good.canReach hG htb
    rcases RecGlobalType.Graph.leafCorr hsa hga hsimA hpa with ⟨hA1, hA2⟩ |
      ⟨q, u, x, ta', Ta', hA1, hA2, hA3, hA4, hA5, hA6⟩ |
      ⟨p, u, x, ta', Ta', hA1, hA2, hA3, hA4, hA5, hA6⟩ | ⟨q, ts, tsA, hA1, hA2, hA3, hA4, hA5⟩ |
      ⟨p, ts, tsA, hA1, hA2, hA3, hA4, hA5⟩
    · have hTb := RecLocalType.treeEq_end hT hA2
      rcases RecGlobalType.Graph.leafCorr hsb hgb hsimB hpb with ⟨hB1, -⟩ |
        ⟨_, _, _, _, _, -, -, hB3, -⟩ | ⟨_, _, _, _, _, -, -, hB3, -⟩ | ⟨_, _, _, -, -, hB3, -⟩ |
        ⟨_, _, _, -, -, hB3, -⟩
      · refine ⟨[], ?_, by simp, by simp⟩
        unfold RecGlobalType.Graph.localPairCheck
        rw [hA1, hB1]
      all_goals (rw [hTb] at hB3; cases hB3)
    · obtain ⟨Tb', hTb, hTT⟩ := RecLocalType.treeEq_send hT hA3
      rcases RecGlobalType.Graph.leafCorr hsb hgb hsimB hpb with ⟨-, hB2⟩ |
        ⟨q', u', y, tb', Tb'', hB1, hB2, hB3, hB4, hB5, hB6⟩ | ⟨_, _, _, _, _, -, -, hB3, -⟩ |
        ⟨_, _, _, -, -, hB3, -⟩ | ⟨_, _, _, -, -, hB3, -⟩
      · rw [hTb] at hB2
        cases hB2
      · rw [hTb] at hB3
        simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc, true_and] at hB3
        obtain ⟨rfl, rfl, rfl⟩ := hB3
        refine ⟨[(graph.rep r (graph.activeNodes r) x, graph.rep r (graph.activeNodes r) y)],
          ?_, ?_, ?_⟩
        · unfold RecGlobalType.Graph.localPairCheck
          rw [hA1, hB1]
          simp
        · have := RecGlobalType.Graph.length_le_maxOut graph graph.succs a
          rw [RecGlobalType.Graph.length_succs_msg hA2] at this
          simpa using this
        · intro pr hpr
          rw [List.mem_singleton] at hpr
          subst hpr
          exact hcont x y ta' tb' Ta' Tb' (.step hra (RecGlobalType.Graph.mem_succs.2
            (Or.inl ⟨_, _, _, hA2⟩))) (.step hrb (RecGlobalType.Graph.mem_succs.2
            (Or.inl ⟨_, _, _, hB2⟩))) (RecGlobalType.canReach_obsEdge hta hA4)
            (RecGlobalType.canReach_obsEdge htb hB4) hA5 hB5 hA6 hB6 hTT
      all_goals (rw [hTb] at hB3; cases hB3)
    · obtain ⟨Tb', hTb, hTT⟩ := RecLocalType.treeEq_recv hT hA3
      rcases RecGlobalType.Graph.leafCorr hsb hgb hsimB hpb with ⟨-, hB2⟩ |
        ⟨_, _, _, _, _, -, -, hB3, -⟩ | ⟨p', u', y, tb', Tb'', hB1, hB2, hB3, hB4, hB5, hB6⟩ |
        ⟨_, _, _, -, -, hB3, -⟩ | ⟨_, _, _, -, -, hB3, -⟩
      · rw [hTb] at hB2
        cases hB2
      · rw [hTb] at hB3
        cases hB3
      · rw [hTb] at hB3
        simp only [RecType.act.injEq, Prod.mk.injEq, and_assoc, true_and] at hB3
        obtain ⟨rfl, rfl, rfl⟩ := hB3
        refine ⟨[(graph.rep r (graph.activeNodes r) x, graph.rep r (graph.activeNodes r) y)],
          ?_, ?_, ?_⟩
        · unfold RecGlobalType.Graph.localPairCheck
          rw [hA1, hB1]
          simp
        · have := RecGlobalType.Graph.length_le_maxOut graph graph.succs a
          rw [RecGlobalType.Graph.length_succs_msg hA2] at this
          simpa using this
        · intro pr hpr
          rw [List.mem_singleton] at hpr
          subst hpr
          exact hcont x y ta' tb' Ta' Tb' (.step hra (RecGlobalType.Graph.mem_succs.2
            (Or.inl ⟨_, _, _, hA2⟩))) (.step hrb (RecGlobalType.Graph.mem_succs.2
            (Or.inl ⟨_, _, _, hB2⟩))) (RecGlobalType.canReach_obsEdge hta hA4)
            (RecGlobalType.canReach_obsEdge htb hB4) hA5 hB5 hA6 hB6 hTT
      all_goals (rw [hTb] at hB3; cases hB3)
    · obtain ⟨tsB', hTb, hlabT, hcontT⟩ := RecLocalType.treeEq_select hT hA3
      rcases RecGlobalType.Graph.leafCorr hsb hgb hsimB hpb with ⟨-, hB2⟩ |
        ⟨_, _, _, _, _, -, -, hB3, -⟩ | ⟨_, _, _, _, _, -, -, hB3, -⟩ |
        ⟨q', ts', tsB, hB1, hB2, hB3, hB4, hB5⟩ | ⟨_, _, _, -, -, hB3, -⟩
      · rw [hTb] at hB2
        cases hB2
      · rw [hTb] at hB3
        cases hB3
      · rw [hTb] at hB3
        cases hB3
      · rw [hTb] at hB3
        simp only [RecType.choice.injEq, Prod.mk.injEq, true_and] at hB3
        obtain ⟨rfl, rfl⟩ := hB3
        have hsame : RecType.Graph.sameLabels ts ts' = true :=
          sameLabels_of_iff fun l => (hA4 l).trans ((hlabT l).trans (hB4 l).symm)
        refine ⟨(RecType.Graph.labelPairs ts ts').map fun pair => (graph.rep r (graph.activeNodes
            r) pair.1,
          graph.rep r (graph.activeNodes r) pair.2), ?_, ?_, ?_⟩
        · unfold RecGlobalType.Graph.localPairCheck
          rw [hA1, hB1]
          simp [hsame]
        · have h1 := RecGlobalType.Graph.length_le_maxOut graph graph.succs a
          rw [RecGlobalType.Graph.length_succs_choice hA2] at h1
          have h2 : (RecType.Graph.labelPairs ts ts').length ≤ ts.length :=
              List.length_filterMap_le _ _
          simp only [List.length_map]
          omega
        · intro pr hpr
          obtain ⟨⟨t1, t2⟩, hmem, rfl⟩ := List.mem_map.1 hpr
          obtain ⟨l, hl1, hl2⟩ := mem_labelPairs hmem
          obtain ⟨TA_l, hTA⟩ := (RecLocalType.Branches.mem_labels_iff _ l).1 ((hA4 l).1
            ((labelLookup_isSome_iff l ts).1 (by simp [hl1])))
          obtain ⟨TB_l, hTB⟩ := (RecLocalType.Branches.mem_labels_iff _ l).1 ((hB4 l).1
            ((labelLookup_isSome_iff l ts').1 (by simp [hl2])))
          obtain ⟨tl1, he1, hs1, hp1⟩ := hA5 l t1 TA_l hl1 hTA
          obtain ⟨tl2, he2, hs2, hp2⟩ := hB5 l t2 TB_l hl2 hTB
          exact hcont t1 t2 tl1 tl2 TA_l TB_l (.step hra (RecGlobalType.Graph.mem_succs.2
            (Or.inr ⟨_, _, _, _, hA2, hl1⟩))) (.step hrb (RecGlobalType.Graph.mem_succs.2
            (Or.inr ⟨_, _, _, _, hB2, hl2⟩))) (RecGlobalType.canReach_obsEdge hta he1)
            (RecGlobalType.canReach_obsEdge htb he2) hs1 hs2 hp1 hp2 (hcontT l TA_l TB_l hTA hTB)
      · rw [hTb] at hB3
        cases hB3
    · obtain ⟨tsB', hTb, hlabT, hcontT⟩ := RecLocalType.treeEq_branch hT hA3
      rcases RecGlobalType.Graph.leafCorr hsb hgb hsimB hpb with ⟨-, hB2⟩ |
        ⟨_, _, _, _, _, -, -, hB3, -⟩ | ⟨_, _, _, _, _, -, -, hB3, -⟩ |
        ⟨_, _, _, -, -, hB3, -⟩ | ⟨p', ts', tsB, hB1, hB2, hB3, hB4, hB5⟩
      · rw [hTb] at hB2
        cases hB2
      · rw [hTb] at hB3
        cases hB3
      · rw [hTb] at hB3
        cases hB3
      · rw [hTb] at hB3
        cases hB3
      · rw [hTb] at hB3
        simp only [RecType.choice.injEq, Prod.mk.injEq, true_and] at hB3
        obtain ⟨rfl, rfl⟩ := hB3
        have hsame : RecType.Graph.sameLabels ts ts' = true :=
          sameLabels_of_iff fun l => (hA4 l).trans ((hlabT l).trans (hB4 l).symm)
        refine ⟨(RecType.Graph.labelPairs ts ts').map fun pair => (graph.rep r (graph.activeNodes
            r) pair.1,
          graph.rep r (graph.activeNodes r) pair.2), ?_, ?_, ?_⟩
        · unfold RecGlobalType.Graph.localPairCheck
          rw [hA1, hB1]
          simp [hsame]
        · have h1 := RecGlobalType.Graph.length_le_maxOut graph graph.succs a
          rw [RecGlobalType.Graph.length_succs_choice hA2] at h1
          have h2 : (RecType.Graph.labelPairs ts ts').length ≤ ts.length :=
              List.length_filterMap_le _ _
          simp only [List.length_map]
          omega
        · intro pr hpr
          obtain ⟨⟨t1, t2⟩, hmem, rfl⟩ := List.mem_map.1 hpr
          obtain ⟨l, hl1, hl2⟩ := mem_labelPairs hmem
          obtain ⟨TA_l, hTA⟩ := (RecLocalType.Branches.mem_labels_iff _ l).1 ((hA4 l).1
            ((labelLookup_isSome_iff l ts).1 (by simp [hl1])))
          obtain ⟨TB_l, hTB⟩ := (RecLocalType.Branches.mem_labels_iff _ l).1 ((hB4 l).1
            ((labelLookup_isSome_iff l ts').1 (by simp [hl2])))
          obtain ⟨tl1, he1, hs1, hp1⟩ := hA5 l t1 TA_l hl1 hTA
          obtain ⟨tl2, he2, hs2, hp2⟩ := hB5 l t2 TB_l hl2 hTB
          exact hcont t1 t2 tl1 tl2 TA_l TB_l (.step hra (RecGlobalType.Graph.mem_succs.2
            (Or.inr ⟨_, _, _, _, hA2, hl1⟩))) (.step hrb (RecGlobalType.Graph.mem_succs.2
            (Or.inr ⟨_, _, _, _, hB2, hl2⟩))) (RecGlobalType.canReach_obsEdge hta he1)
            (RecGlobalType.canReach_obsEdge htb he2) hs1 hs2 hp1 hp2 (hcontT l TA_l TB_l hTA hTB)
  simp only [RecGlobalType.Graph.mergeB]
  apply RecGlobalType.Graph.localExplore_complete graph _ Rel (graph.maxOut graph.succs) hclosed
  · intro pr hpr
    obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.1 hpr
    have hx' := (RecGlobalType.Graph.mem_reachFrom _ _ _ _).1 hx
    split at hpx
    · rename_i hact
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.1 hpx
      obtain ⟨tx, htx, hsx⟩ := RecGlobalType.Graph.sim_reach hs0 hx'
      obtain ⟨Tx, hTx⟩ := RecGlobalType.projects_canReach h htx
      have hgx := RecGlobalType.Good.canReach hG htx
      have hne := RecGlobalType.Graph.leaves_ne_nil hacyc _ x rfl hx' tx hgx
        (RecGlobalType.labelsValid_canReach hl htx) hsx hact
      obtain ⟨hr1, hr2⟩ := RecGlobalType.Graph.mem_leaves.1
        (RecGlobalType.Graph.rep_mem_leaves hne)
      obtain ⟨hl1, hl2⟩ := RecGlobalType.Graph.mem_leaves.1 hleaf
      obtain ⟨t1, ht1, hs1, hp1⟩ := RecGlobalType.Graph.projects_leaf hr1 hgx hsx hTx
      obtain ⟨t2, ht2, hs2, hp2⟩ := RecGlobalType.Graph.projects_leaf hl1 hgx hsx hTx
      exact ⟨t1, t2, Tx, Tx,
        RecGlobalType.Graph.Reach.trans hx' (RecGlobalType.Graph.reach_succs_of_leaf hr1),
        RecGlobalType.Graph.Reach.trans hx' (RecGlobalType.Graph.reach_succs_of_leaf hl1),
        hr2, hl2, RecGlobalType.canReach_trans' htx ht1, RecGlobalType.canReach_trans' htx ht2,
        hs1, hs2, hp1, hp2, RecType.TreeEq.refl _⟩
    · exact absurd hpx List.not_mem_nil
  · have hcard : (Finset.univ.filter (fun p : Fin graph.size × Fin graph.size =>
        p ∉ ([] : List (Fin graph.size × Fin graph.size)))).card ≤ graph.size * graph.size := by
      refine (Finset.card_le_univ _).trans ?_
      simp
    have h1 := Nat.mul_le_mul_left (graph.maxOut graph.succs) hcard
    have h2 : graph.maxOut graph.succs * (graph.size * graph.size) ≤
        graph.size * graph.size * (graph.maxOut graph.succs + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      exact Nat.le_add_right _ _
    omega

/-- Completeness: on closed, guarded, label-valid types, every projection is computed, up to
regular-tree equality. -/
theorem RecGlobalType.project?_complete {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {G : RecGlobalType P S L} (hc : G.Closed) (hg : G.Guarded)
    (hl : G.LabelsValid) {r : P} {T : RecLocalType P S L}
    (h : RecGlobalType.Projects r G T) :
    ∃ T', G.project? r = some T' ∧ T'.TreeEq T := by
  have hG : G.Good := ⟨hc, hg⟩
  have hs0 := RecGlobalType.resolve_adequate hc hg
  have hself : (RecGlobalType.Graph.reachFrom G.resolve (RecGlobalType.Graph.succs G.resolve)
      [G.resolve.root]).all (fun x => !RecGlobalType.Graph.selfB G.resolve r x) = true := by
    refine List.all_eq_true.2 fun x hx => ?_
    have hx' := (RecGlobalType.Graph.mem_reachFrom _ _ _ _).1 hx
    obtain ⟨t, ht, hs⟩ := RecGlobalType.Graph.sim_reach hs0 hx'
    have hgt := RecGlobalType.Good.canReach hG ht
    cases hsb : (RecGlobalType.Graph.selfB G.resolve) r x
    · rfl
    · exfalso
      unfold RecGlobalType.Graph.selfB at hsb
      rcases RecGlobalType.Graph.sim_head hgt.1 hgt.2 hs with ⟨-, h2⟩ |
        ⟨p, q, u, t', x', h1, h2, -⟩ | ⟨p, q, bs, ts, h1, h2, -, -⟩ <;> rw [h2] at hsb
      · simp only [Bool.false_eq_true] at hsb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb
        obtain ⟨rfl, rfl⟩ := hsb
        exact RecGlobalType.not_projectable_of_self' ht (Or.inl ⟨u, t', h1⟩) ⟨T, h⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb
        obtain ⟨rfl, rfl⟩ := hsb
        exact RecGlobalType.not_projectable_of_self' ht (Or.inr ⟨bs, h1⟩) ⟨T, h⟩
  have hprod : (RecGlobalType.Graph.productiveB G.resolve) r = true :=
    (RecGlobalType.productiveB_iff hc hg r).2 (RecGlobalType.productive_of_projects h)
  have hmerge := RecGlobalType.Graph.mergeB_complete G.resolve hG hl hs0 hprod h
  have hc' : G.closedAt 0 = true := hc
  have hg' : G.guardedAt 0 = true := hg
  have hl' : G.labelsCheck = true := (RecGlobalType.labelsCheck_iff G).2 hl
  have hp : G.project? r =
      some (RecGlobalType.Graph.readback G.resolve r (RecGlobalType.Graph.activeNodes G.resolve r)
      (G.resolve.size + 1) [] (RecGlobalType.Graph.rep G.resolve r (RecGlobalType.Graph.activeNodes
          G.resolve r) G.resolve.root)) := by
    unfold RecGlobalType.project?
    simp only [hc', hg', hl', Bool.and_self, ↓reduceIte, hself, hprod, hmerge]
  exact ⟨_, hp, RecGlobalType.projects_unique' (RecGlobalType.project?_sound hp) h⟩

mutual
/-- A readback is guarded: every variable sits under an action of its binder. -/
private theorem RecGlobalType.Graph.readback_guarded {P S L : Type} [DecidableEq P]
    [DecidableEq L] (graph : RecGlobalType.Graph P S L) (r : P)
    (active : List (Fin graph.size)) :
    ∀ (fuel : Nat) (stk : List (Fin graph.size)) (z : Fin graph.size),
      (graph.readback r active fuel stk z).guardedAt 0 = true
  | 0, _, _ => rfl
  | fuel + 1, stk, z => by
    simp only [RecGlobalType.Graph.readback]
    split
    · simp [RecType.guardedAt]
    · split
      · simpa [RecType.guardedAt] using
          RecGlobalType.Graph.readback_guarded graph r active fuel (z :: stk) _
      · simpa [RecType.guardedAt] using
          RecGlobalType.Graph.readback_guarded graph r active fuel (z :: stk) _
      · simpa [RecType.guardedAt] using
          RecGlobalType.Graph.readback_branches_guarded graph r active fuel (z :: stk) _
      · simpa [RecType.guardedAt] using
          RecGlobalType.Graph.readback_branches_guarded graph r active fuel (z :: stk) _
      · rfl

/-- The branch list of a readback is guarded. -/
private theorem RecGlobalType.Graph.readback_branches_guarded {P S L : Type} [DecidableEq P]
    [DecidableEq L] (graph : RecGlobalType.Graph P S L) (r : P)
    (active : List (Fin graph.size)) (fuel : Nat) (stk : List (Fin graph.size)) :
    ∀ (targets : List (L × Fin graph.size)),
      (targets.foldr (fun entry rest => RecLocalType.Branches.cons entry.1
        (graph.readback r active fuel stk (graph.rep r active entry.2)) rest)
        RecLocalType.Branches.nil).guardedAt = true
  | [] => rfl
  | e :: rest => by
    simp only [List.foldr_cons, RecType.Branches.guardedAt, Bool.and_eq_true]
    exact ⟨RecGlobalType.Graph.readback_guarded graph r active fuel stk _,
      RecGlobalType.Graph.readback_branches_guarded graph r active fuel stk rest⟩
end

/-- The labels of a branch list built from targets are the targets' labels. -/
private theorem RecLocalType.Branches.labels_foldr {P S L α : Type}
    (f : L × α → RecLocalType P S L) :
    ∀ (targets : List (L × α)),
      (targets.foldr (fun entry rest => RecLocalType.Branches.cons entry.1 (f entry) rest)
        RecLocalType.Branches.nil).labels = targets.map Prod.fst
  | [] => rfl
  | e :: rest => by
    have ih := RecLocalType.Branches.labels_foldr f rest
    simp only [RecType.Branches.labels, RecType.Branches.entries, List.foldr_cons,
      List.map_cons] at ih ⊢
    rw [ih]

/-- The targets of a select or branch local node are those of a choice head. -/
private theorem RecGlobalType.Graph.localNode_targets {P S L : Type} [DecidableEq P]
    {graph : RecGlobalType.Graph P S L} {r : P} {active : List (Fin graph.size)}
    {z : Fin graph.size} {q : P} {ts : List (L × Fin graph.size)}
    (h : graph.localNode r active z = some (.select q ts) ∨
      graph.localNode r active z = some (.branch q ts)) :
    ∃ p q', graph.head z = some (RecGlobalType.Node.choice p q' ts) := by
  unfold RecGlobalType.Graph.localNode at h
  split at h
  · simp at h
  · revert h
    cases hh : graph.head z with
    | none => simp
    | some m =>
      cases m with
      | «end» => simp
      | «alias» t => simp
      | act hd' y =>
        obtain ⟨p, q', u⟩ := hd'
        simp only
        split_ifs <;> simp
      | choice hd' ts' =>
        obtain ⟨p, q'⟩ := hd'
        simp only
        split_ifs <;> simp_all

mutual
/-- A readback is label-valid when the targets of its select and branch nodes have distinct,
nonempty labels. -/
private theorem RecGlobalType.Graph.readback_labelsValid {P S L : Type} [DecidableEq P]
    [DecidableEq L] (graph : RecGlobalType.Graph P S L) (r : P)
    (active : List (Fin graph.size))
    (hlab : ∀ z q ts, (graph.localNode r active z = some (.select q ts) ∨
      graph.localNode r active z = some (.branch q ts)) → (ts.map Prod.fst).Nodup ∧ ts ≠ []) :
    ∀ (fuel : Nat) (stk : List (Fin graph.size)) (z : Fin graph.size),
      (graph.readback r active fuel stk z).LabelsValid
  | 0, _, _ => .end
  | fuel + 1, stk, z => by
    simp only [RecGlobalType.Graph.readback]
    split
    · exact .var
    · split
      · exact .mu (.act (RecGlobalType.Graph.readback_labelsValid graph r active hlab fuel
          (z :: stk) _))
      · exact .mu (.act (RecGlobalType.Graph.readback_labelsValid graph r active hlab fuel
          (z :: stk) _))
      · rename_i q ts hloc
        obtain ⟨hnd, hne⟩ := hlab z q ts (Or.inl hloc)
        refine .mu (.choice ?_ (RecGlobalType.Graph.readback_branches_labelsValid graph r active
          hlab fuel (z :: stk) ts hnd))
        obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
        simp
      · rename_i p ts hloc
        obtain ⟨hnd, hne⟩ := hlab z p ts (Or.inr hloc)
        refine .mu (.choice ?_ (RecGlobalType.Graph.readback_branches_labelsValid graph r active
          hlab fuel (z :: stk) ts hnd))
        obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
        simp
      · exact .end

/-- The branch list of a readback is label-valid for targets with distinct labels. -/
private theorem RecGlobalType.Graph.readback_branches_labelsValid {P S L : Type}
    [DecidableEq P] [DecidableEq L] (graph : RecGlobalType.Graph P S L) (r : P)
    (active : List (Fin graph.size))
    (hlab : ∀ z q ts, (graph.localNode r active z = some (.select q ts) ∨
      graph.localNode r active z = some (.branch q ts)) → (ts.map Prod.fst).Nodup ∧ ts ≠ [])
    (fuel : Nat) (stk : List (Fin graph.size)) :
    ∀ (targets : List (L × Fin graph.size)), (targets.map Prod.fst).Nodup →
      (targets.foldr (fun entry rest => RecLocalType.Branches.cons entry.1
        (graph.readback r active fuel stk (graph.rep r active entry.2)) rest)
        RecLocalType.Branches.nil).LabelsValid
  | [], _ => .nil
  | e :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldr_cons]
    refine .cons ?_ (RecGlobalType.Graph.readback_labelsValid graph r active hlab fuel stk _)
      (RecGlobalType.Graph.readback_branches_labelsValid graph r active hlab fuel stk rest hnd.2)
    rw [RecLocalType.Branches.labels_foldr]
    exact hnd.1
end

/-- A computed projection is closed, guarded and label-valid. -/
theorem RecGlobalType.project?_closed_guarded_labelsValid {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {G : RecGlobalType P S L} {r : P}
    {T : RecLocalType P S L} (h : G.project? r = some T) :
    T.Closed ∧ T.Guarded ∧ T.LabelsValid := by
  unfold RecGlobalType.project? at h
  split at h
  · rename_i hgate
    simp only [Bool.and_eq_true] at hgate
    have hl := (RecGlobalType.labelsCheck_iff G).1 hgate.2
    simp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨RecGlobalType.Graph.readback_closedAt _ _ _ _ [] _,
        RecGlobalType.Graph.readback_guarded _ _ _ _ [] _,
        RecGlobalType.Graph.readback_labelsValid _ _ _ (fun z q ts hz => ?_) _ [] _⟩
      obtain ⟨p, q', hh⟩ := RecGlobalType.Graph.localNode_targets hz
      exact RecGlobalType.resolve_head_choice hl hh
    · cases h
  · cases h

/-- Projections are unique up to regular-tree equality. -/
theorem RecGlobalType.Projects.unique {P S L : Type} [DecidableEq L] {r : P}
    {G : RecGlobalType P S L} {T T' : RecLocalType P S L}
    (h : RecGlobalType.Projects r G T) (h' : RecGlobalType.Projects r G T') : T.TreeEq T' := by
  exact RecGlobalType.projects_unique' h h'

/-- Projection is invariant under regular-tree equality of label-valid global types
(presentation and unfolding). -/
theorem RecGlobalType.Projects.of_treeEq {P S L : Type} [DecidableEq L] {r : P}
    {G G' : RecGlobalType P S L} {T : RecLocalType P S L} (hl' : G'.LabelsValid)
    (hG : G.TreeEq G') (h : RecGlobalType.Projects r G T) :
    RecGlobalType.Projects r G' T := by
  exact RecGlobalType.projects_of_treeEq' hl' hG h

/-- Projection is closed under regular-tree equality of local types. -/
theorem RecGlobalType.Projects.treeEq_right {P S L : Type} [DecidableEq L] {r : P}
    {G : RecGlobalType P S L} {T T' : RecLocalType P S L} (hT : T.TreeEq T')
    (h : RecGlobalType.Projects r G T) : RecGlobalType.Projects r G T' := by
  exact RecGlobalType.projects_treeEq_right' hT h

/-- A self-interaction involves the role. -/
private theorem RecGlobalType.Graph.involvedB_of_selfB {P S L : Type} [DecidableEq P]
    {graph : RecGlobalType.Graph P S L} {r : P} {x : Fin graph.size}
    (h : graph.selfB r x = true) : graph.involvedB r x = true := by
  unfold RecGlobalType.Graph.selfB at h
  unfold RecGlobalType.Graph.involvedB
  split at h <;> simp_all

/-- A role outside a closed, guarded, label-valid type projects to `end`. -/
theorem RecGlobalType.project?_of_not_mem_participants {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {G : RecGlobalType P S L} (hc : G.Closed)
    (hg : G.Guarded) (hl : G.LabelsValid) {r : P} (hr : r ∉ G.participants) :
    G.project? r = some .end := by
  have hG : G.Good := ⟨hc, hg⟩
  have hs0 := RecGlobalType.resolve_adequate hc hg
  have hnact : ∀ x,
      RecGlobalType.Graph.Reach (RecGlobalType.Graph.succs G.resolve) [G.resolve.root] x →
      x ∉ (RecGlobalType.Graph.activeNodes G.resolve) r := by
    intro x hx hxa
    obtain ⟨y, hy, hiy⟩ := (RecGlobalType.Graph.mem_activeNodes _ r x).1 hxa
    obtain ⟨t, ht, hs⟩ := RecGlobalType.Graph.sim_reach hs0 (RecGlobalType.Graph.Reach.trans hx hy)
    have hgt := RecGlobalType.Good.canReach hG ht
    have hinv := (RecGlobalType.Graph.involved_iff hgt.1 hgt.2 hs r).2 hiy
    exact hr (RecGlobalType.participants_canReach ht
      (RecGlobalType.mem_participants_of_headInv hinv))
  have hself : (RecGlobalType.Graph.reachFrom G.resolve (RecGlobalType.Graph.succs G.resolve)
      [G.resolve.root]).all (fun x => !RecGlobalType.Graph.selfB G.resolve r x) = true := by
    refine List.all_eq_true.2 fun x hx => ?_
    have hx' := (RecGlobalType.Graph.mem_reachFrom _ _ _ _).1 hx
    cases hsb : (RecGlobalType.Graph.selfB G.resolve) r x
    · rfl
    · exact absurd ((RecGlobalType.Graph.mem_activeNodes _ r x).2
        ⟨x, .base List.mem_cons_self, RecGlobalType.Graph.involvedB_of_selfB hsb⟩) (hnact x hx')
  have hprod : (RecGlobalType.Graph.productiveB G.resolve) r = true :=
    (RecGlobalType.Graph.productiveB_spec _ r).2 fun x hx ha => absurd ha (hnact x hx)
  have hmerge : (RecGlobalType.Graph.mergeB G.resolve) r = true := by
    simp only [RecGlobalType.Graph.mergeB]
    have hpairs : ((RecGlobalType.Graph.reachFrom G.resolve (RecGlobalType.Graph.succs G.resolve)
        [G.resolve.root]).flatMap fun x =>
        if RecGlobalType.Graph.activeSilentB G.resolve r (RecGlobalType.Graph.activeNodes G.resolve
            r) x = true then
          (RecGlobalType.Graph.leaves G.resolve r (RecGlobalType.Graph.activeNodes G.resolve r)
              x).map fun leaf =>
            (RecGlobalType.Graph.rep G.resolve r (RecGlobalType.Graph.activeNodes G.resolve r) x,
                leaf)
        else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro x hx
      have hx' := (RecGlobalType.Graph.mem_reachFrom _ _ _ _).1 hx
      have hna : RecGlobalType.Graph.activeSilentB G.resolve r (RecGlobalType.Graph.activeNodes
          G.resolve r) x = false := by
        unfold RecGlobalType.Graph.activeSilentB
        simp [hnact x hx']
      simp [hna]
    rw [hpairs]
    rfl
  have hroot := hnact _ (.base List.mem_cons_self)
  have hrep : RecGlobalType.Graph.rep G.resolve r (RecGlobalType.Graph.activeNodes G.resolve r)
      G.resolve.root = G.resolve.root :=
    RecGlobalType.Graph.rep_of_not_activeSilent (by
      unfold RecGlobalType.Graph.activeSilentB
      simp [hroot])
  have hc' : G.closedAt 0 = true := hc
  have hg' : G.guardedAt 0 = true := hg
  have hl' : G.labelsCheck = true := (RecGlobalType.labelsCheck_iff G).2 hl
  unfold RecGlobalType.project?
  simp only [hc', hg', hl', Bool.and_self, ↓reduceIte, hself, hprod, hmerge, hrep,
    Option.some.injEq]
  simp only [RecGlobalType.Graph.readback, RecGlobalType.Graph.stackIndex,
    RecGlobalType.Graph.localNode_of_not_mem hroot]

/-- A reachable principal self-interaction makes its principal unprojectable. -/
theorem RecGlobalType.not_projectable_of_self {P S L : Type} [DecidableEq L] {r : P}
    {G G' : RecGlobalType P S L} (hreach : RecGlobalType.obsLTS.CanReach G G')
    (hself : (∃ u next, G'.hnf = .msg r r u next) ∨ ∃ bs, G'.hnf = RecGlobalType.choice r r bs) :
    ¬ RecGlobalType.Projectable r G := by
  exact RecGlobalType.not_projectable_of_self' hreach hself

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
  obtain ⟨hc, hg, hl, hp⟩ := h
  refine ⟨hc', hg', hl', fun r hr => ?_⟩
  rw [← RecGlobalType.participants_eq_of_treeEq hc hg hl hc' hg' hl' hG] at hr
  obtain ⟨T, hT⟩ := hp r hr
  exact ⟨T, RecGlobalType.Projects.of_treeEq hl' hG hT⟩

/-! ## Agreement with finite projection -/

mutual
/-- The embedding keeps participants (term part). -/
private theorem GlobalType.participants_toRec' {P S L : Type} [DecidableEq P] :
    ∀ (G : GlobalType P S L), G.toRec.participants = G.participants
  | .end => rfl
  | .msg _ _ _ n => by
    simp only [GlobalType.toRec, RecGlobalType.participants, GlobalType.participants,
      GlobalType.participants_toRec' n]
  | .choice _ _ bs => by
    simp only [GlobalType.toRec, RecGlobalType.participants, GlobalType.participants,
      GlobalType.Branches.participants_toRec' bs]

/-- The embedding keeps participants (branch part). -/
private theorem GlobalType.Branches.participants_toRec' {P S L : Type} [DecidableEq P] :
    ∀ (bs : GlobalType.Branches P S L), bs.toRec.participants = bs.participants
  | .nil => rfl
  | .cons _ h t => by
    simp only [GlobalType.Branches.toRec, RecGlobalType.Branches.participants,
      GlobalType.Branches.participants, GlobalType.participants_toRec' h,
      GlobalType.Branches.participants_toRec' t]
end

/-- The embedding keeps participants. -/
theorem GlobalType.participants_toRec {P S L : Type} [DecidableEq P] (G : GlobalType P S L) :
    G.toRec.participants = G.participants := by
  exact GlobalType.participants_toRec' G

/-- Embedded finite global types are their own head normal form. -/
private theorem GlobalType.hnf_toRec {P S L : Type} (G : GlobalType P S L) :
    G.toRec.hnf = G.toRec := by
  cases G <;> rfl

/-- Embedded finite local types are their own head normal form. -/
private theorem LocalType.hnf_toRec {P S L : Type} (t : LocalType P S L) :
    t.toRec.hnf = t.toRec := by
  cases t <;> rfl

/-- Lookup commutes with the embedding of global branch lists. -/
private theorem GlobalType.Branches.lookup_toRec {P S L : Type} [DecidableEq L] (l : L) :
    ∀ (bs : GlobalType.Branches P S L), bs.toRec.lookup l = (bs.lookup l).map GlobalType.toRec
  | .nil => rfl
  | .cons label hd tl => by
    simp only [GlobalType.Branches.toRec, RecType.Branches.lookup,
      GlobalType.Branches.lookup]
    split
    · rfl
    · exact GlobalType.Branches.lookup_toRec l tl

/-- Lookup commutes with the embedding of local branch lists. -/
private theorem LocalType.Branches.lookup_toRec {P S L : Type} [DecidableEq L] (l : L) :
    ∀ (ts : LocalType.Branches P S L), ts.toRec.lookup l = (ts.lookup l).map LocalType.toRec
  | .nil => rfl
  | .cons label hd tl => by
    simp only [LocalType.Branches.toRec, RecType.Branches.lookup,
      LocalType.Branches.lookup]
    split
    · rfl
    · exact LocalType.Branches.lookup_toRec l tl

/-- The embedding keeps the labels of global branch lists. -/
private theorem GlobalType.Branches.labels_toRec' {P S L : Type} :
    ∀ (bs : GlobalType.Branches P S L), bs.toRec.labels = bs.labels
  | .nil => rfl
  | .cons label hd tl => by
    have ih := GlobalType.Branches.labels_toRec' tl
    simp only [GlobalType.Branches.toRec, RecType.Branches.labels,
      RecType.Branches.entries, GlobalType.Branches.labels, GlobalType.Branches.entries,
      List.map_cons] at ih ⊢
    rw [ih]

/-- The embedding keeps the labels of local branch lists. -/
private theorem LocalType.Branches.labels_toRec' {P S L : Type} :
    ∀ (ts : LocalType.Branches P S L), ts.toRec.labels = ts.labels
  | .nil => rfl
  | .cons label hd tl => by
    have ih := LocalType.Branches.labels_toRec' tl
    simp only [LocalType.Branches.toRec, RecType.Branches.labels,
      RecType.Branches.entries, LocalType.Branches.labels, LocalType.Branches.entries,
      List.map_cons] at ih ⊢
    rw [ih]

/-- Entries of an embedded global branch list are embedded entries. -/
private theorem GlobalType.Branches.mem_entries_toRec {P S L : Type} {l : L}
    {A : RecGlobalType P S L} :
    ∀ {bs : GlobalType.Branches P S L}, (l, A) ∈ bs.toRec.entries →
      ∃ g, (l, g) ∈ bs.entries ∧ A = g.toRec
  | .nil, h => by simp [GlobalType.Branches.toRec, RecType.Branches.entries] at h
  | .cons label hd tl, h => by
    simp only [GlobalType.Branches.toRec, RecType.Branches.entries, List.mem_cons,
      Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨hd, by simp [GlobalType.Branches.entries], rfl⟩
    · obtain ⟨g, hg, rfl⟩ := GlobalType.Branches.mem_entries_toRec h
      exact ⟨g, by simp [GlobalType.Branches.entries, hg], rfl⟩

/-- A lookup of a global branch list finds an entry. -/
private theorem GlobalType.Branches.mem_entries_of_lookup' {P S L : Type} [DecidableEq L]
    {l : L} {g : GlobalType P S L} :
    ∀ {bs : GlobalType.Branches P S L}, bs.lookup l = some g → (l, g) ∈ bs.entries
  | .nil, h => by simp [GlobalType.Branches.lookup] at h
  | .cons label hd tl, h => by
    simp only [GlobalType.Branches.lookup] at h
    split at h
    · rename_i hl
      simp only [Option.some.injEq] at h
      subst h hl
      simp [GlobalType.Branches.entries]
    · simp [GlobalType.Branches.entries, GlobalType.Branches.mem_entries_of_lookup' h]

/-- The entries of a global branch list with distinct labels are found by `lookup`. -/
private theorem GlobalType.Branches.lookup_of_mem_entries' {P S L : Type} [DecidableEq L]
    {l : L} {g : GlobalType P S L} :
    ∀ {bs : GlobalType.Branches P S L}, bs.LabelsWellFormed → (l, g) ∈ bs.entries →
      bs.lookup l = some g
  | .nil, _, h => by simp [GlobalType.Branches.entries] at h
  | .cons label hd tl, .cons hn _ ht, h => by
    simp only [GlobalType.Branches.entries, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [GlobalType.Branches.lookup]
    · have hl : l ≠ label := fun hl => hn (by
        rw [← hl]
        exact List.mem_map.2 ⟨(l, g), h, rfl⟩)
      simp only [GlobalType.Branches.lookup, hl, ↓reduceIte]
      exact GlobalType.Branches.lookup_of_mem_entries' ht h

/-- The continuations of a label-well-formed branch list are label-well-formed. -/
private theorem GlobalType.Branches.labelsWellFormed_of_mem {P S L : Type} {l : L}
    {g : GlobalType P S L} :
    ∀ {bs : GlobalType.Branches P S L}, bs.LabelsWellFormed → (l, g) ∈ bs.entries →
      g.LabelsWellFormed
  | .nil, _, h => by simp [GlobalType.Branches.entries] at h
  | .cons _ _ _, .cons _ hh ht, h => by
    simp only [GlobalType.Branches.entries, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hh
    · exact GlobalType.Branches.labelsWellFormed_of_mem ht h

/-- Principal projection of a branch list keeps labels and projects every continuation. -/
private theorem GlobalType.Branches.projectBranches_spec {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {r : P} :
    ∀ {bs : GlobalType.Branches P S L} {ts : LocalType.Branches P S L},
      bs.projectBranches r = some ts → ts.labels = bs.labels ∧
        ∀ l g, bs.lookup l = some g → ∃ t, ts.lookup l = some t ∧ g.project r = some t
  | .nil, ts, h => by
    simp only [GlobalType.Branches.projectBranches, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun l g hg => by simp [GlobalType.Branches.lookup] at hg⟩
  | .cons label hd tl, ts, h => by
    simp only [GlobalType.Branches.projectBranches] at h
    split at h
    · rename_i hd' tl' hhd htl
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨ih1, ih2⟩ := GlobalType.Branches.projectBranches_spec htl
      refine ⟨?_, fun l g hg => ?_⟩
      · simp only [LocalType.Branches.labels, LocalType.Branches.entries,
          GlobalType.Branches.labels, GlobalType.Branches.entries, List.map_cons] at ih1 ⊢
        rw [ih1]
      · simp only [GlobalType.Branches.lookup] at hg
        split at hg
        · rename_i hl
          simp only [Option.some.injEq] at hg
          subst hg
          exact ⟨hd', by simp [LocalType.Branches.lookup, hl], hhd⟩
        · rename_i hl
          obtain ⟨t, ht, hp⟩ := ih2 l g hg
          exact ⟨t, by simp [LocalType.Branches.lookup, hl, ht], hp⟩
    · cases h

/-- Principal projection of a branch list succeeds when every continuation projects. -/
private theorem GlobalType.Branches.projectBranches_isSome {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {r : P} :
    ∀ {bs : GlobalType.Branches P S L},
      (∀ l g, (l, g) ∈ bs.entries → (g.project r).isSome = true) →
        (bs.projectBranches r).isSome = true
  | .nil, _ => rfl
  | .cons label hd tl, h => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (h label hd (by
      simp [GlobalType.Branches.entries]))
    obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.1
      (GlobalType.Branches.projectBranches_isSome (bs := tl) fun l g hm => h l g (by
        simp [GlobalType.Branches.entries, hm]))
    simp [GlobalType.Branches.projectBranches, ht, hts]

/-- Every continuation of a branch list with a projection list projects into the list. -/
private theorem GlobalType.Branches.projectList_spec {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {r : P} :
    ∀ {bs : GlobalType.Branches P S L} {ls : List (LocalType P S L)},
      bs.projectList r = some ls →
        (∀ l g, (l, g) ∈ bs.entries → ∃ t ∈ ls, g.project r = some t) ∧
        ∀ t ∈ ls, ∃ l g, (l, g) ∈ bs.entries ∧ g.project r = some t
  | .nil, ls, h => by
    simp only [GlobalType.Branches.projectList, Option.some.injEq] at h
    subst h
    exact ⟨fun l g hm => by simp [GlobalType.Branches.entries] at hm, fun t ht => by simp at ht⟩
  | .cons label hd tl, ls, h => by
    simp only [GlobalType.Branches.projectList] at h
    split at h
    · rename_i hd' tl' hhd htl
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨ih1, ih2⟩ := GlobalType.Branches.projectList_spec htl
      refine ⟨fun l g hm => ?_, fun t ht => ?_⟩
      · simp only [GlobalType.Branches.entries, List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | hm
        · exact ⟨hd', List.mem_cons_self, hhd⟩
        · obtain ⟨t, ht, hp⟩ := ih1 l g hm
          exact ⟨t, List.mem_cons_of_mem _ ht, hp⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨label, hd, by simp [GlobalType.Branches.entries], hhd⟩
        · obtain ⟨l, g, hm, hp⟩ := ih2 t ht
          exact ⟨l, g, by simp [GlobalType.Branches.entries, hm], hp⟩
    · cases h

/-- A branch list whose continuations all project has a projection list. -/
private theorem GlobalType.Branches.projectList_isSome {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {r : P} :
    ∀ {bs : GlobalType.Branches P S L},
      (∀ l g, (l, g) ∈ bs.entries → (g.project r).isSome = true) →
        (bs.projectList r).isSome = true
  | .nil, _ => rfl
  | .cons label hd tl, h => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (h label hd (by
      simp [GlobalType.Branches.entries]))
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1
      (GlobalType.Branches.projectList_isSome (bs := tl) fun l g hm => h l g (by
        simp [GlobalType.Branches.entries, hm]))
    simp [GlobalType.Branches.projectList, ht, hls]

/-- Third-party projection of a branch list: a nonempty list whose continuations all project
brace-equally to the result. -/
private theorem GlobalType.Branches.projectThirdParty_spec {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {r : P} {bs : GlobalType.Branches P S L}
    {t : LocalType P S L} (h : bs.projectThirdParty r = some t) :
    bs ≠ .nil ∧
      ∀ l g, (l, g) ∈ bs.entries → ∃ t', g.project r = some t' ∧ t.braceEq t' = true := by
  cases bs with
  | nil => simp [GlobalType.Branches.projectThirdParty] at h
  | cons label hd tl =>
    refine ⟨(by intro h0; cases h0), ?_⟩
    simp only [GlobalType.Branches.projectThirdParty] at h
    split at h
    · rename_i hd' rest hhd hrest
      split at h
      · rename_i hall
        simp only [Option.some.injEq] at h
        subst h
        have hpair : ∀ t' ∈ hd' :: rest, hd'.braceEq t' = true := fun t' ht' =>
          List.all_eq_true.1 (List.all_eq_true.1 hall hd' List.mem_cons_self) t' ht'
        intro l g hm
        simp only [GlobalType.Branches.entries, List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | hm
        · exact ⟨hd', hhd, hpair hd' List.mem_cons_self⟩
        · obtain ⟨t', ht', hp⟩ := (GlobalType.Branches.projectList_spec hrest).1 l g hm
          exact ⟨t', hp, hpair t' (List.mem_cons_of_mem _ ht')⟩
      · cases h
    · cases h

/-- Third-party projection of a nonempty branch list succeeds when all continuations project
pairwise brace-equally. -/
private theorem GlobalType.Branches.projectThirdParty_isSome {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {r : P} {bs : GlobalType.Branches P S L}
    (hne : bs ≠ .nil) (hp : ∀ l g, (l, g) ∈ bs.entries → (g.project r).isSome = true)
    (hbr : ∀ l g t l' g' t', (l, g) ∈ bs.entries → g.project r = some t →
      (l', g') ∈ bs.entries → g'.project r = some t' → t.braceEq t' = true) :
    (bs.projectThirdParty r).isSome = true := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons label hd tl =>
    have hmhd : (label, hd) ∈ (GlobalType.Branches.cons label hd tl).entries := by
      simp [GlobalType.Branches.entries]
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hp label hd hmhd)
    have hmtl : ∀ l g, (l, g) ∈ tl.entries →
        (l, g) ∈ (GlobalType.Branches.cons label hd tl).entries := fun l g hm => by
      simp [GlobalType.Branches.entries, hm]
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1
      (GlobalType.Branches.projectList_isSome (bs := tl) fun l g hm => hp l g (hmtl l g hm))
    have hsrc : ∀ s ∈ t :: ls, ∃ l g, (l, g) ∈ (GlobalType.Branches.cons label hd tl).entries ∧
        g.project r = some s := by
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨label, hd, hmhd, ht⟩
      · obtain ⟨l, g, hm, hpr⟩ := (GlobalType.Branches.projectList_spec hls).2 s hs
        exact ⟨l, g, hmtl l g hm, hpr⟩
    have hall : ((t :: ls).all fun s => (t :: ls).all (LocalType.braceEq s)) = true := by
      refine List.all_eq_true.2 fun s hs => List.all_eq_true.2 fun s' hs' => ?_
      obtain ⟨l, g, hm, hpr⟩ := hsrc s hs
      obtain ⟨l', g', hm', hpr'⟩ := hsrc s' hs'
      exact hbr l g s l' g' s' hm hpr hm' hpr'
    simp only [GlobalType.Branches.projectThirdParty, ht, hls, hall, ↓reduceIte,
      Option.isSome_some]

mutual
/-- A finite global type without the role projects onto it as `end`. -/
private theorem GlobalType.project_of_not_mem' {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {r : P} :
    ∀ (G : GlobalType P S L), G.LabelsWellFormed → r ∉ G.participants → G.project r = some .end
  | .end, _, _ => rfl
  | .msg p q _ n, hwf, hr => by
    simp only [GlobalType.participants, Finset.mem_insert, not_or] at hr
    cases hwf with
    | msg hn =>
      simp only [GlobalType.project, hr.1, hr.2.1, ↓reduceIte]
      exact GlobalType.project_of_not_mem' n hn hr.2.2
  | .choice p q bs, hwf, hr => by
    simp only [GlobalType.participants, Finset.mem_insert, not_or] at hr
    cases hwf with
    | choice hne hb =>
      simp only [GlobalType.project, hr.1, hr.2.1, ↓reduceIte]
      have hall : ∀ l g, (l, g) ∈ bs.entries → g.project r = some .end :=
        GlobalType.Branches.project_of_not_mem' bs hb hr.2.2
      have hsome := GlobalType.Branches.projectThirdParty_isSome (r := r) hne
        (fun l g hm => by rw [hall l g hm]; rfl)
        (fun l g t l' g' t' hm hp hm' hp' => by
          rw [hall l g hm] at hp
          rw [hall l' g' hm'] at hp'
          cases hp
          cases hp'
          rfl)
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨-, hspec⟩ := GlobalType.Branches.projectThirdParty_spec ht
      cases bs with
      | nil => exact absurd rfl hne
      | cons label hd tl =>
        obtain ⟨t', ht', -⟩ := hspec label hd (by simp [GlobalType.Branches.entries])
        rw [hall label hd (by simp [GlobalType.Branches.entries])] at ht'
        cases ht'
        rw [ht]
        simp only [GlobalType.Branches.projectThirdParty] at ht
        split at ht
        · rename_i hd' rest hhd _
          split at ht
          · simp only [Option.some.injEq] at ht
            subst ht
            rw [hall label hd (by simp [GlobalType.Branches.entries])] at hhd
            cases hhd
            rfl
          · cases ht
        · cases ht

/-- The continuations of a branch list without the role project onto it as `end`. -/
private theorem GlobalType.Branches.project_of_not_mem' {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {r : P} :
    ∀ (bs : GlobalType.Branches P S L), bs.LabelsWellFormed → r ∉ bs.participants →
      ∀ l g, (l, g) ∈ bs.entries → g.project r = some .end
  | .nil, _, _, _, _, h => by simp [GlobalType.Branches.entries] at h
  | .cons _ hd tl, hwf, hr, l, g, h => by
    simp only [GlobalType.Branches.participants, Finset.mem_union, not_or] at hr
    cases hwf with
    | cons _ hh ht =>
      simp only [GlobalType.Branches.entries, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact GlobalType.project_of_not_mem' g hh hr.1
      · exact GlobalType.Branches.project_of_not_mem' tl ht hr.2 l g h
end

/-- Third-party projection returns the projection of one of the continuations. -/
private theorem GlobalType.Branches.projectThirdParty_head {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {r : P} {bs : GlobalType.Branches P S L}
    {t : LocalType P S L} (h : bs.projectThirdParty r = some t) :
    ∃ l g, (l, g) ∈ bs.entries ∧ g.project r = some t := by
  cases bs with
  | nil => simp [GlobalType.Branches.projectThirdParty] at h
  | cons label hd tl =>
    simp only [GlobalType.Branches.projectThirdParty] at h
    split at h
    · rename_i hd' rest hhd _
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨label, hd, by simp [GlobalType.Branches.entries], hhd⟩
      · cases h
    · cases h

/-- The embedding of a nonempty branch list is nonempty. -/
private theorem GlobalType.Branches.toRec_ne_nil {P S L : Type}
    {bs : GlobalType.Branches P S L} (h : bs ≠ .nil) : bs.toRec ≠ .nil := by
  cases bs with
  | nil => exact absurd rfl h
  | cons _ _ _ => intro h0; cases h0

mutual
/-- Finite projections are well formed. -/
private theorem GlobalType.project_wellFormed' {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {r : P} :
    ∀ (G : GlobalType P S L), G.LabelsWellFormed → ∀ t, G.project r = some t → t.WellFormed
  | .end, _, t, h => by
    simp only [GlobalType.project, Option.some.injEq] at h
    subst h
    exact .end
  | .msg p q _ n, hwf, t, h => by
    cases hwf with
    | msg hn =>
      simp only [GlobalType.project] at h
      by_cases h1 : r = p
      · rw [ite_eq_left h1] at h
        by_cases h2 : p = q
        · rw [ite_eq_left h2] at h
          cases h
        · rw [ite_eq_right h2] at h
          obtain ⟨tn, htn, rfl⟩ := Option.map_eq_some_iff.1 h
          exact .send (GlobalType.project_wellFormed' n hn tn htn)
      · rw [ite_eq_right h1] at h
        by_cases h3 : r = q
        · rw [ite_eq_left h3] at h
          obtain ⟨tn, htn, rfl⟩ := Option.map_eq_some_iff.1 h
          exact .recv (GlobalType.project_wellFormed' n hn tn htn)
        · rw [ite_eq_right h3] at h
          exact GlobalType.project_wellFormed' n hn t h
  | .choice p q bs, hwf, t, h => by
    cases hwf with
    | choice _ hb =>
      simp only [GlobalType.project] at h
      by_cases h1 : r = p
      · rw [ite_eq_left h1] at h
        by_cases h2 : p = q
        · rw [ite_eq_left h2] at h
          cases h
        · rw [ite_eq_right h2] at h
          obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.1 h
          exact .select (GlobalType.Branches.projectBranches_wellFormed' bs hb ts hts)
      · rw [ite_eq_right h1] at h
        by_cases h3 : r = q
        · rw [ite_eq_left h3] at h
          obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.1 h
          exact .branch (GlobalType.Branches.projectBranches_wellFormed' bs hb ts hts)
        · rw [ite_eq_right h3] at h
          obtain ⟨l, g, hm, hg⟩ := GlobalType.Branches.projectThirdParty_head h
          exact GlobalType.Branches.project_wellFormed_entries bs hb l g hm t hg

/-- Principal projections of label-well-formed branch lists are well formed. -/
private theorem GlobalType.Branches.projectBranches_wellFormed' {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {r : P} :
    ∀ (bs : GlobalType.Branches P S L), bs.LabelsWellFormed → ∀ ts,
      bs.projectBranches r = some ts → ts.WellFormed
  | .nil, _, ts, h => by
    simp only [GlobalType.Branches.projectBranches, Option.some.injEq] at h
    subst h
    exact .nil
  | .cons label hd tl, hwf, ts, h => by
    cases hwf with
    | cons hn hh ht =>
      simp only [GlobalType.Branches.projectBranches] at h
      split at h
      · rename_i hd' tl' hhd htl
        simp only [Option.some.injEq] at h
        subst h
        refine .cons ?_ (GlobalType.project_wellFormed' hd hh hd' hhd)
          (GlobalType.Branches.projectBranches_wellFormed' tl ht tl' htl)
        rw [(GlobalType.Branches.projectBranches_spec htl).1]
        exact hn
      · cases h

/-- Projections of the continuations of a label-well-formed branch list are well formed. -/
private theorem GlobalType.Branches.project_wellFormed_entries {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {r : P} :
    ∀ (bs : GlobalType.Branches P S L), bs.LabelsWellFormed → ∀ l g, (l, g) ∈ bs.entries →
      ∀ t, g.project r = some t → t.WellFormed
  | .nil, _, _, _, hm, _, _ => by simp [GlobalType.Branches.entries] at hm
  | .cons _ hd tl, hwf, l, g, hm, t, h => by
    cases hwf with
    | cons _ hh ht =>
      simp only [GlobalType.Branches.entries, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact GlobalType.project_wellFormed' g hh t h
      · exact GlobalType.Branches.project_wellFormed_entries tl ht l g hm t h
end

/-- A role dormant at an embedded label-well-formed finite type is not a participant. -/
private theorem GlobalType.not_mem_of_dormant {P S L : Type} [DecidableEq P] [DecidableEq L]
    {r : P} {G : GlobalType P S L} (hwf : G.LabelsWellFormed) (hd : G.toRec.Dormant r) :
    r ∉ G.participants := by
  intro hmem
  rw [← GlobalType.participants_toRec] at hmem
  obtain ⟨G', hG', hi⟩ := (RecGlobalType.mem_participants_iff (GlobalType.toRec_closed G)
    (GlobalType.toRec_guarded G) ((GlobalType.labelsValid_toRec_iff G).2 hwf)).1 hmem
  exact hd ⟨G', hG', hi⟩

/-- Embedded finite projections, up to regular-tree equality of the local type. -/
private def GlobalType.NativeRel {P S L : Type} [DecidableEq P] [DecidableEq S] [DecidableEq L]
    (r : P) (A : RecGlobalType P S L) (B : RecLocalType P S L) : Prop :=
  ∃ (g : GlobalType P S L) (t : LocalType P S L), A = g.toRec ∧ g.LabelsWellFormed ∧
    g.project r = some t ∧ t.toRec.TreeEq B

mutual
/-- A finite projection gives a projection layer of the embedding. -/
private theorem GlobalType.claimA {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {r : P} :
    ∀ (G : GlobalType P S L), G.LabelsWellFormed → ∀ t, G.project r = some t →
      ∀ B, t.toRec.TreeEq B → RecGlobalType.ProjLeaf (GlobalType.NativeRel r) r G.toRec B
  | .end, _, t, h, B, hB => by
    simp only [GlobalType.project, Option.some.injEq] at h
    subst h
    exact .dormant (RecGlobalType.dormant_of_hnf_end rfl) (RecLocalType.treeEq_end hB rfl)
  | .msg p q u n, hwf, t, h, B, hB => by
    cases hwf with
    | msg hn =>
      simp only [GlobalType.project] at h
      by_cases h1 : r = p
      · rw [ite_eq_left h1] at h
        subst h1
        by_cases h2 : r = q
        · rw [ite_eq_left h2] at h
          cases h
        · rw [ite_eq_right h2] at h
          obtain ⟨tn, htn, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨B', hB', hsB⟩ := RecLocalType.treeEq_send hB rfl
          exact .send rfl (fun hq => h2 hq.symm) hB' ⟨n, tn, rfl, hn, htn, hsB⟩
      · rw [ite_eq_right h1] at h
        by_cases h3 : r = q
        · rw [ite_eq_left h3] at h
          subst h3
          obtain ⟨tn, htn, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨B', hB', hsB⟩ := RecLocalType.treeEq_recv hB rfl
          exact .recv rfl (fun hp => h1 hp.symm) hB' ⟨n, tn, rfl, hn, htn, hsB⟩
        · rw [ite_eq_right h3] at h
          by_cases hd : (GlobalType.msg p q u n).toRec.Dormant r
          · have hend := GlobalType.project_of_not_mem' _ (.msg hn)
              (GlobalType.not_mem_of_dormant (.msg hn) hd)
            simp only [GlobalType.project] at hend
            rw [ite_eq_right h1, ite_eq_right h3, h] at hend
            cases hend
            exact .dormant hd (RecLocalType.treeEq_end hB rfl)
          · exact .silentMsg rfl h1 h3 hd (GlobalType.claimA n hn t h B hB)
  | .choice p q bs, hwf, t, h, B, hB => by
    cases hwf with
    | choice hne hb =>
      simp only [GlobalType.project] at h
      by_cases h1 : r = p
      · rw [ite_eq_left h1] at h
        subst h1
        by_cases h2 : r = q
        · rw [ite_eq_left h2] at h
          cases h
        · rw [ite_eq_right h2] at h
          obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨tsB, hB', hlab, hcont⟩ := RecLocalType.treeEq_select hB rfl
          obtain ⟨hl1, hl2⟩ := GlobalType.Branches.projectBranches_spec hts
          refine .select rfl (fun hq => h2 hq.symm) hB' (fun l => ?_) fun l G_l B_l hG hBl => ?_
          · rw [GlobalType.Branches.labels_toRec', ← hl1, ← LocalType.Branches.labels_toRec']
            exact hlab l
          · rw [GlobalType.Branches.lookup_toRec] at hG
            obtain ⟨g_l, hgl, rfl⟩ := Option.map_eq_some_iff.1 hG
            obtain ⟨t_l, htl, hpl⟩ := hl2 l g_l hgl
            have hts' : ts.toRec.lookup l = some t_l.toRec := by
              rw [LocalType.Branches.lookup_toRec, htl]
              rfl
            exact ⟨g_l, t_l, rfl, GlobalType.Branches.labelsWellFormed_of_mem hb
              (GlobalType.Branches.mem_entries_of_lookup' hgl), hpl, hcont l _ _ hts' hBl⟩
      · rw [ite_eq_right h1] at h
        by_cases h3 : r = q
        · rw [ite_eq_left h3] at h
          subst h3
          obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨tsB, hB', hlab, hcont⟩ := RecLocalType.treeEq_branch hB rfl
          obtain ⟨hl1, hl2⟩ := GlobalType.Branches.projectBranches_spec hts
          refine .branch rfl (fun hp => h1 hp.symm) hB' (fun l => ?_) fun l G_l B_l hG hBl => ?_
          · rw [GlobalType.Branches.labels_toRec', ← hl1, ← LocalType.Branches.labels_toRec']
            exact hlab l
          · rw [GlobalType.Branches.lookup_toRec] at hG
            obtain ⟨g_l, hgl, rfl⟩ := Option.map_eq_some_iff.1 hG
            obtain ⟨t_l, htl, hpl⟩ := hl2 l g_l hgl
            have hts' : ts.toRec.lookup l = some t_l.toRec := by
              rw [LocalType.Branches.lookup_toRec, htl]
              rfl
            exact ⟨g_l, t_l, rfl, GlobalType.Branches.labelsWellFormed_of_mem hb
              (GlobalType.Branches.mem_entries_of_lookup' hgl), hpl, hcont l _ _ hts' hBl⟩
        · rw [ite_eq_right h3] at h
          by_cases hd : (GlobalType.choice p q bs).toRec.Dormant r
          · have hend := GlobalType.project_of_not_mem' _ (.choice hne hb)
              (GlobalType.not_mem_of_dormant (.choice hne hb) hd)
            simp only [GlobalType.project] at hend
            rw [ite_eq_right h1, ite_eq_right h3, h] at hend
            cases hend
            exact .dormant hd (RecLocalType.treeEq_end hB rfl)
          · obtain ⟨-, hspec⟩ := GlobalType.Branches.projectThirdParty_spec h
            have hwt : t.WellFormed := by
              obtain ⟨l, g, hm, hg⟩ := GlobalType.Branches.projectThirdParty_head h
              exact GlobalType.Branches.project_wellFormed_entries bs hb l g hm t hg
            refine .silentChoice rfl h1 h3 hd (GlobalType.Branches.toRec_ne_nil hne)
              fun l G_l hm => ?_
            obtain ⟨g_l, hgm, rfl⟩ := GlobalType.Branches.mem_entries_toRec hm
            obtain ⟨t', ht', hbr⟩ := hspec l g_l hgm
            have hwt' := GlobalType.Branches.project_wellFormed_entries bs hb l g_l hgm t' ht'
            have heq := (LocalType.treeEq_toRec_iff_braceEq hwt hwt').2 hbr
            exact GlobalType.Branches.claimA bs hb l g_l hgm t' ht' B
              (RecType.TreeEq.trans (RecType.TreeEq.symm heq) hB)

/-- Branch part of `claimA`. -/
private theorem GlobalType.Branches.claimA {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {r : P} :
    ∀ (bs : GlobalType.Branches P S L), bs.LabelsWellFormed → ∀ l g, (l, g) ∈ bs.entries →
      ∀ t, g.project r = some t → ∀ B, t.toRec.TreeEq B →
        RecGlobalType.ProjLeaf (GlobalType.NativeRel r) r g.toRec B
  | .nil, _, _, _, hm, _, _, _, _ => by simp [GlobalType.Branches.entries] at hm
  | .cons _ hd tl, hwf, l, g, hm, t, h, B, hB => by
    cases hwf with
    | cons _ hh ht =>
      simp only [GlobalType.Branches.entries, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact GlobalType.claimA g hh t h B hB
      · exact GlobalType.Branches.claimA tl ht l g hm t h B hB
end

/-- A finite projection is a projection of the embedding. -/
private theorem GlobalType.projects_toRec {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {r : P} {G : GlobalType P S L} {t : LocalType P S L}
    (hwf : G.LabelsWellFormed) (h : G.project r = some t) :
    RecGlobalType.Projects r G.toRec t.toRec := by
  refine ⟨GlobalType.NativeRel r, ⟨G, t, rfl, hwf, h, RecType.TreeEq.refl _⟩, ?_⟩
  rintro A B ⟨g, t', rfl, hwf', h', hT⟩
  exact GlobalType.claimA g hwf' t' h' B hT

mutual
/-- A projection of the embedding makes the finite projection defined. -/
private theorem GlobalType.claimB {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {r : P} :
    ∀ (G : GlobalType P S L), G.LabelsWellFormed → ∀ T, RecGlobalType.Projects r G.toRec T →
      (G.project r).isSome = true
  | .end, _, _, _ => rfl
  | .msg p q u n, hwf, T, h => by
    cases hwf with
    | msg hn =>
      simp only [GlobalType.project]
      by_cases h1 : r = p
      · rw [ite_eq_left h1]
        subst h1
        by_cases h2 : r = q
        · subst h2
          exact absurd ⟨T, h⟩ (RecGlobalType.not_projectable_of_self'
            (_root_.Cslib.LTS.CanReach.refl _ _) (Or.inl ⟨u, n.toRec, rfl⟩))
        · rw [ite_eq_right h2]
          obtain ⟨R, hRG, hR⟩ := h
          obtain ⟨T', -, hR'⟩ := RecGlobalType.ProjLeaf.inv_send' (hR _ _ hRG) rfl
            (fun hq => h2 hq.symm)
          have := GlobalType.claimB n hn T' ⟨R, hR', hR⟩
          simpa using this
      · rw [ite_eq_right h1]
        by_cases h3 : r = q
        · rw [ite_eq_left h3]
          subst h3
          obtain ⟨R, hRG, hR⟩ := h
          obtain ⟨T', -, hR'⟩ := RecGlobalType.ProjLeaf.inv_recv' (hR _ _ hRG) rfl
            (fun hp => h1 hp.symm)
          have := GlobalType.claimB n hn T' ⟨R, hR', hR⟩
          simpa using this
        · rw [ite_eq_right h3]
          exact GlobalType.claimB n hn T (RecGlobalType.projects_silentMsg' h rfl h1 h3)
  | .choice p q bs, hwf, T, h => by
    cases hwf with
    | choice hne hb =>
      have hlk : ∀ l g, (l, g) ∈ bs.entries → bs.toRec.lookup l = some g.toRec := by
        intro l g hm
        rw [GlobalType.Branches.lookup_toRec, GlobalType.Branches.lookup_of_mem_entries' hb hm]
        rfl
      simp only [GlobalType.project]
      by_cases h1 : r = p
      · rw [ite_eq_left h1]
        subst h1
        by_cases h2 : r = q
        · subst h2
          exact absurd ⟨T, h⟩ (RecGlobalType.not_projectable_of_self'
            (_root_.Cslib.LTS.CanReach.refl _ _) (Or.inr ⟨bs.toRec, rfl⟩))
        · rw [ite_eq_right h2]
          obtain ⟨R, hRG, hR⟩ := h
          obtain ⟨tsA, -, hl, hc⟩ := RecGlobalType.ProjLeaf.inv_select' (hR _ _ hRG) rfl
            (fun hq => h2 hq.symm)
          have hall : ∀ l g, (l, g) ∈ bs.entries → (g.project r).isSome = true := by
            intro l g hm
            obtain ⟨T_l, hTl⟩ := (RecLocalType.Branches.mem_labels_iff _ l).1 ((hl l).1
              ((RecGlobalType.Branches.mem_labels_iff _ l).2 ⟨_, hlk l g hm⟩))
            exact GlobalType.Branches.claimB bs hb l g hm T_l ⟨R, hc l _ T_l (hlk l g hm) hTl, hR⟩
          have := GlobalType.Branches.projectBranches_isSome hall
          simpa using this
      · rw [ite_eq_right h1]
        by_cases h3 : r = q
        · rw [ite_eq_left h3]
          subst h3
          obtain ⟨R, hRG, hR⟩ := h
          obtain ⟨tsA, -, hl, hc⟩ := RecGlobalType.ProjLeaf.inv_branch' (hR _ _ hRG) rfl
            (fun hp => h1 hp.symm)
          have hall : ∀ l g, (l, g) ∈ bs.entries → (g.project r).isSome = true := by
            intro l g hm
            obtain ⟨T_l, hTl⟩ := (RecLocalType.Branches.mem_labels_iff _ l).1 ((hl l).1
              ((RecGlobalType.Branches.mem_labels_iff _ l).2 ⟨_, hlk l g hm⟩))
            exact GlobalType.Branches.claimB bs hb l g hm T_l ⟨R, hc l _ T_l (hlk l g hm) hTl, hR⟩
          have := GlobalType.Branches.projectBranches_isSome hall
          simpa using this
        · rw [ite_eq_right h3]
          have hall : ∀ l g, (l, g) ∈ bs.entries → RecGlobalType.Projects r g.toRec T :=
            fun l g hm => RecGlobalType.projects_silentChoice' h rfl h1 h3 (hlk l g hm)
          refine GlobalType.Branches.projectThirdParty_isSome hne
            (fun l g hm => GlobalType.Branches.claimB bs hb l g hm T (hall l g hm)) ?_
          intro l g t l' g' t' hm hp hm' hp'
          have hwg := GlobalType.Branches.labelsWellFormed_of_mem hb hm
          have hwg' := GlobalType.Branches.labelsWellFormed_of_mem hb hm'
          have hu := RecGlobalType.projects_unique' (hall l g hm) (GlobalType.projects_toRec hwg hp)
          have hu' := RecGlobalType.projects_unique' (hall l' g' hm')
            (GlobalType.projects_toRec hwg' hp')
          exact (LocalType.treeEq_toRec_iff_braceEq (GlobalType.project_wellFormed' g hwg t hp)
            (GlobalType.project_wellFormed' g' hwg' t' hp')).1
            (RecType.TreeEq.trans (RecType.TreeEq.symm hu) hu')

/-- Branch part of `claimB`. -/
private theorem GlobalType.Branches.claimB {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {r : P} :
    ∀ (bs : GlobalType.Branches P S L), bs.LabelsWellFormed → ∀ l g, (l, g) ∈ bs.entries →
      ∀ T, RecGlobalType.Projects r g.toRec T → (g.project r).isSome = true
  | .nil, _, _, _, hm, _, _ => by simp [GlobalType.Branches.entries] at hm
  | .cons _ hd tl, hwf, l, g, hm, T, h => by
    cases hwf with
    | cons _ hh ht =>
      simp only [GlobalType.Branches.entries, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact GlobalType.claimB g hh T h
      · exact GlobalType.Branches.claimB tl ht l g hm T h
end

/-- F1: on label-well-formed finite global types, the recursive projection is defined exactly
when the finite one is. -/
theorem GlobalType.project?_toRec_isSome {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {G : GlobalType P S L} (hG : G.LabelsWellFormed) (r : P) :
    (G.toRec.project? r).isSome = (G.project r).isSome := by
  have hc := GlobalType.toRec_closed G
  have hg := GlobalType.toRec_guarded G
  have hl := (GlobalType.labelsValid_toRec_iff G).2 hG
  cases hn : G.project r with
  | some t =>
    obtain ⟨T, hT, -⟩ := RecGlobalType.project?_complete hc hg hl (GlobalType.projects_toRec hG hn)
    rw [hT]
    rfl
  | none =>
    cases hp : G.toRec.project? r with
    | none => rfl
    | some T =>
      have := GlobalType.claimB G hG T (RecGlobalType.project?_sound hp)
      rw [hn] at this
      cases this

/-- F2: on label-well-formed finite global types, a finite projection is computed by the
recursive projection, up to regular-tree equality. -/
theorem GlobalType.project?_toRec {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] {G : GlobalType P S L} (hG : G.LabelsWellFormed) {r : P}
    {t : LocalType P S L} (h : G.project r = some t) :
    ∃ T, G.toRec.project? r = some T ∧ T.TreeEq t.toRec := by
  exact RecGlobalType.project?_complete (GlobalType.toRec_closed G) (GlobalType.toRec_guarded G)
    ((GlobalType.labelsValid_toRec_iff G).2 hG) (GlobalType.projects_toRec hG h)

/-- F3: the embedding is well-formed exactly when the finite global type is. -/
theorem GlobalType.wellFormed_toRec_iff {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] (G : GlobalType P S L) : G.toRec.WellFormed ↔ G.WellFormed := by
  constructor
  · rintro ⟨-, -, hl, hp⟩
    have hG := (GlobalType.labelsValid_toRec_iff G).1 hl
    refine ⟨hG, fun peer hpeer => ?_⟩
    obtain ⟨T, hT⟩ := hp peer (by rw [GlobalType.participants_toRec]; exact hpeer)
    exact GlobalType.claimB G hG T hT
  · rintro ⟨hG, hp⟩
    refine ⟨GlobalType.toRec_closed G, GlobalType.toRec_guarded G,
      (GlobalType.labelsValid_toRec_iff G).2 hG, fun peer hpeer => ?_⟩
    rw [GlobalType.participants_toRec] at hpeer
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hp peer hpeer)
    exact ⟨t.toRec, GlobalType.projects_toRec hG ht⟩

/-! ## Inversions and silent induction -/

/-- Inversion at a dormant continuation. -/
theorem RecGlobalType.Projects.inv_dormant {P S L : Type} [DecidableEq L] {r : P}
    {G : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.Projects r G T)
    (hd : G.Dormant r) : T.hnf = .end := by
  obtain ⟨R, hRG, hR⟩ := h
  exact RecGlobalType.ProjLeaf.inv_dormant' (hR G T hRG) hd

/-- Inversion at a message sent by `r`. -/
theorem RecGlobalType.Projects.inv_send {P S L : Type} [DecidableEq L] {r q : P} {u : S}
    {G G' : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.Projects r G T)
    (hG : G.hnf = .msg r q u G') (hq : q ≠ r) :
    ∃ T', T.hnf = .send q u T' ∧ RecGlobalType.Projects r G' T' := by
  obtain ⟨R, hRG, hR⟩ := h
  obtain ⟨T', hT, hR'⟩ := RecGlobalType.ProjLeaf.inv_send' (hR G T hRG) hG hq
  exact ⟨T', hT, R, hR', hR⟩

/-- Inversion at a message received by `r`. -/
theorem RecGlobalType.Projects.inv_recv {P S L : Type} [DecidableEq L] {r p : P} {u : S}
    {G G' : RecGlobalType P S L} {T : RecLocalType P S L} (h : RecGlobalType.Projects r G T)
    (hG : G.hnf = .msg p r u G') (hp : p ≠ r) :
    ∃ T', T.hnf = .recv p u T' ∧ RecGlobalType.Projects r G' T' := by
  obtain ⟨R, hRG, hR⟩ := h
  obtain ⟨T', hT, hR'⟩ := RecGlobalType.ProjLeaf.inv_recv' (hR G T hRG) hG hp
  exact ⟨T', hT, R, hR', hR⟩

/-- Inversion at a choice made by `r`. -/
theorem RecGlobalType.Projects.inv_select {P S L : Type} [DecidableEq L] {r q : P}
    {G : RecGlobalType P S L} {bs : RecGlobalType.Branches P S L} {T : RecLocalType P S L}
    (h : RecGlobalType.Projects r G T) (hG : G.hnf = RecGlobalType.choice r q bs) (hq : q ≠ r) :
    ∃ ts, T.hnf = .select q ts ∧ (∀ l, l ∈ bs.labels ↔ l ∈ ts.labels) ∧
      ∀ l (G_l : RecGlobalType P S L) (T_l : RecLocalType P S L),
        bs.lookup l = some G_l → ts.lookup l = some T_l → RecGlobalType.Projects r G_l T_l := by
  obtain ⟨R, hRG, hR⟩ := h
  obtain ⟨ts, hT, hl, hc⟩ := RecGlobalType.ProjLeaf.inv_select' (hR G T hRG) hG hq
  exact ⟨ts, hT, hl, fun l G_l T_l h1 h2 => ⟨R, hc l G_l T_l h1 h2, hR⟩⟩

/-- Inversion at a choice offered to `r`. -/
theorem RecGlobalType.Projects.inv_branch {P S L : Type} [DecidableEq L] {r p : P}
    {G : RecGlobalType P S L} {bs : RecGlobalType.Branches P S L} {T : RecLocalType P S L}
    (h : RecGlobalType.Projects r G T) (hG : G.hnf = RecGlobalType.choice p r bs) (hp : p ≠ r) :
    ∃ ts, T.hnf = .branch p ts ∧ (∀ l, l ∈ bs.labels ↔ l ∈ ts.labels) ∧
      ∀ l (G_l : RecGlobalType P S L) (T_l : RecLocalType P S L),
        bs.lookup l = some G_l → ts.lookup l = some T_l → RecGlobalType.Projects r G_l T_l := by
  obtain ⟨R, hRG, hR⟩ := h
  obtain ⟨ts, hT, hl, hc⟩ := RecGlobalType.ProjLeaf.inv_branch' (hR G T hRG) hG hp
  exact ⟨ts, hT, hl, fun l G_l T_l h1 h2 => ⟨R, hc l G_l T_l h1 h2, hR⟩⟩

/-- Inversion at a message silent for `r`: the continuation has the same projection. -/
theorem RecGlobalType.Projects.inv_silentMsg {P S L : Type} [DecidableEq L] {r p q : P}
    {u : S} {G G' : RecGlobalType P S L} {T : RecLocalType P S L}
    (h : RecGlobalType.Projects r G T) (hG : G.hnf = .msg p q u G') (hp : r ≠ p)
    (hq : r ≠ q) : RecGlobalType.Projects r G' T := by
  exact RecGlobalType.projects_silentMsg' h hG hp hq

/-- Inversion at a choice silent for `r`: every branch has the same projection. -/
theorem RecGlobalType.Projects.inv_silentChoice {P S L : Type} [DecidableEq L] {r p q : P}
    {G G_l : RecGlobalType P S L} {bs : RecGlobalType.Branches P S L} {l : L}
    {T : RecLocalType P S L} (h : RecGlobalType.Projects r G T)
    (hG : G.hnf = RecGlobalType.choice p q bs) (hp : r ≠ p) (hq : r ≠ q)
    (hl : bs.lookup l = some G_l) :
    RecGlobalType.Projects r G_l T := by
  exact RecGlobalType.projects_silentChoice' h hG hp hq hl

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
  induction h with
  | dormant hd hT => exact leaf _ _ (.dormant hd hT) (Or.inl hd)
  | send h1 hq hT hR =>
    exact leaf _ _ (.send h1 hq hT hR) (Or.inr (RecGlobalType.involved_of_msg_left h1))
  | recv h1 hp hT hR =>
    exact leaf _ _ (.recv h1 hp hT hR) (Or.inr (RecGlobalType.involved_of_msg_right h1))
  | select h1 hq hT hl hc =>
    exact leaf _ _ (.select h1 hq hT hl hc) (Or.inr (RecGlobalType.involved_of_choice_left h1))
  | branch h1 hp hT hl hc =>
    exact leaf _ _ (.branch h1 hp hT hl hc)
      (Or.inr (RecGlobalType.involved_of_choice_right h1))
  | silentMsg h1 hp hq hnd hpl ih => exact silentMsg _ _ _ _ _ _ h1 hp hq hnd hpl ih
  | silentChoice h1 hp hq hnd hne hall ih =>
    exact silentChoice _ _ _ _ _ h1 hp hq hnd hne fun l G_l hm => ⟨hall l G_l hm, ih l G_l hm⟩

end Cslib.SessionTypes
