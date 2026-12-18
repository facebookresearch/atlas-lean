/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Pomset.Automaton
public import CSLibExt.Computability.Automata.Pomset.Grammar
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Union

/-!
# Finite pomset automata for context-free pomset grammars

Kappé, Brunet, Luttik, Silva and Zanasi, *On series-parallel pomset languages: rationality,
context-freeness and automata*, J. Log. Algebr. Methods Program. 103 (2019), 130–153,
Theorem 6.1 (grammar to automaton), <https://arxiv.org/abs/1812.03058v2>.
-/

@[expose] public section

namespace Cslib.Pomset

private theorem seq_assoc {α : Type*} (p q r : Pom α) :
    seq (seq p q) r = seq p (seq q r) := by
  induction p using Quotient.inductionOn with | _ p =>
  induction q using Quotient.inductionOn with | _ q =>
  induction r using Quotient.inductionOn with | _ r =>
  refine Quotient.sound ⟨OrderIso.sumLexAssoc _ _ _, ?_⟩
  intro i
  change (p.Event ⊕ q.Event) ⊕ r.Event at i
  rcases i with (i | i) | i <;> rfl

private def subterms {N α : Type*} [DecidableEq (Term N α)] :
    Term N α → Finset (Term N α)
  | .seq t u => insert (.seq t u) (subterms t ∪ subterms u)
  | .par t u => insert (.par t u) (subterms t ∪ subterms u)
  | t => {t}

private theorem mem_subterms_self {N α : Type*} [DecidableEq (Term N α)] (t : Term N α) :
    t ∈ subterms t := by
  cases t <;> simp [subterms]

private theorem subterms_subset {N α : Type*} [DecidableEq (Term N α)]
    {t u : Term N α} (h : u ∈ subterms t) : subterms u ⊆ subterms t := by
  induction t with
  | empty =>
    obtain rfl : u = .empty := by simpa [subterms] using h
    exact Finset.Subset.rfl
  | letter a =>
    obtain rfl : u = .letter a := by simpa [subterms] using h
    exact Finset.Subset.rfl
  | var n =>
    obtain rfl : u = .var n := by simpa [subterms] using h
    exact Finset.Subset.rfl
  | seq t v ih jh =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h ⊢
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    · exact (jh h).trans fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  | par t v ih jh =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h ⊢
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    · exact (jh h).trans fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)

private def grammarTerms {N α : Type*} [Fintype N] [DecidableEq (Term N α)]
    (G : Grammar N α) : Finset (Term N α) :=
  (Finset.univ.image Term.var) ∪ G.rules.biUnion (subterms ∘ Prod.snd)

private theorem var_mem_grammarTerms {N α : Type*} [Fintype N] [DecidableEq (Term N α)]
    (G : Grammar N α) (n : N) : Term.var n ∈ grammarTerms G :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n, Finset.mem_univ _, rfl⟩)

private theorem rhs_mem_grammarTerms {N α : Type*} [Fintype N] [DecidableEq (Term N α)]
    {G : Grammar N α} {n t} (h : (n, t) ∈ G.rules) : t ∈ grammarTerms G :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(n, t), h, mem_subterms_self t⟩)

private theorem subterms_subset_grammarTerms {N α : Type*} [Fintype N]
    [DecidableEq (Term N α)] {G : Grammar N α} {t : Term N α} (ht : t ∈ grammarTerms G) :
    subterms t ⊆ grammarTerms G := by
  rcases Finset.mem_union.mp ht with h | h
  · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp h
    simpa [subterms] using var_mem_grammarTerms G n
  · obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp h
    intro u hu
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, subterms_subset h hu⟩)

private inductive GrammarState (T : Type*)
  | sink
  | finish
  | term (t : T)
  | choose (t : T)

private instance {T : Type*} [Finite T] : Finite (GrammarState T) := by
  let encode : GrammarState T → Bool ⊕ (T ⊕ T) := fun
    | .sink => .inl false
    | .finish => .inl true
    | .term t => .inr (.inl t)
    | .choose t => .inr (.inr t)
  refine Finite.of_injective encode ?_
  intro x y
  cases x <;> cases y <;> simp [encode]

private abbrev States {N α : Type*} (terms : Finset (Term N α)) :=
  GrammarState {t // t ∈ terms}

private def stateLanguage {N α : Type*} [Finite N] (G : Grammar N α)
    {terms : Finset (Term N α)} : States terms → Pom α → Prop
  | .sink, _ => False
  | .finish, p | .choose _, p => p = empty
  | .term t, p => G.Derives t.val p

private noncomputable def grammarDelta {N α : Type*} {terms : Finset (Term N α)} :
    States terms → α → States terms := by
  classical
  exact fun
    | .term t, a => if t.val = .letter a then .finish else .sink
    | _, _ => .sink

-- A choice of production consumes nothing. A sequential product consumes its left factor
-- in a fork with an empty branch, then continues at its right factor.
private noncomputable def grammarFork {N α : Type*} [Finite N] (G : Grammar N α)
    {terms : Finset (Term N α)} : States terms → States terms → States terms → States terms := by
  classical
  exact fun
    | .term t, .choose rhs, .finish =>
        match t.val with
        | .var n => if (n, rhs.val) ∈ G.rules then .term rhs else .sink
        | _ => .sink
    | .term t, .term left, .finish =>
        match t.val with
        | .seq x y =>
            if h : left.val = x ∧ y ∈ terms then .term ⟨y, h.2⟩ else .sink
        | _ => .sink
    | .term t, .term left, .term right =>
        if t.val = .par left.val right.val then .finish else .sink
    | _, _, _ => .sink

private noncomputable def grammarPA {N α : Type*} [Finite N] (G : Grammar N α)
    (terms : Finset (Term N α)) : PA (States terms) α where
  final := {q | stateLanguage G q empty}
  delta := grammarDelta
  gamma := grammarFork G

private theorem grammarDelta_sound {N α : Type*} [Finite N] {G : Grammar N α}
    {terms : Finset (Term N α)} {q : States terms} {a : α} {v : Pom α}
    (hv : stateLanguage G (grammarDelta q a) v) : stateLanguage G q (seq (atom a) v) := by
  unfold grammarDelta at hv
  split at hv
  · rename_i t
    split at hv
    · rename_i ht
      change v = empty at hv
      change G.Derives t.val (seq (atom a) v)
      rw [hv, seq_empty, ht]
      exact .letter a
    · exact False.elim hv
  · exact False.elim hv

private theorem grammarFork_sound {N α : Type*} [Finite N] {G : Grammar N α}
    {terms : Finset (Term N α)} {q r s : States terms} {u v w : Pom α}
    (hu : stateLanguage G r u) (hv : stateLanguage G s v)
    (hw : stateLanguage G (grammarFork G q r s) w) : stateLanguage G q (seq (par u v) w) := by
  unfold grammarFork at hw
  split at hw
  · rename_i t rhs
    change u = empty at hu
    change v = empty at hv
    change G.Derives t.val (seq (par u v) w)
    rw [hu, hv, empty_par, empty_seq]
    split at hw
    · rename_i n ht
      rw [ht]
      split at hw
      · exact .rule ‹(n, rhs.val) ∈ G.rules› hw
      · exact False.elim hw
    · exact False.elim hw
  · rename_i t left
    change v = empty at hv
    change G.Derives t.val (seq (par u v) w)
    rw [hv, par_empty]
    split at hw
    · rename_i x y ht
      rw [ht]
      split at hw
      · rename_i h
        exact .seq (h.1 ▸ (show G.Derives left.val u from hu)) hw
      · exact False.elim hw
    · exact False.elim hw
  · rename_i t left right
    split at hw
    · rename_i ht
      change w = empty at hw
      change G.Derives t.val (seq (par u v) w)
      rw [hw, seq_empty, ht]
      exact .par hu hv
    · exact False.elim hw
  · exact False.elim hw

-- A trace acts by prefixing its label to any pomset in the destination's language.
private theorem grammarTrace_sound {N α : Type*} [Finite N] {G : Grammar N α}
    {terms : Finset (Term N α)} {q r : States terms} {u : Pom α}
    (h : (grammarPA G terms).Trace q u r) :
    ∀ {v}, stateLanguage G r v → stateLanguage G q (seq u v) := by
  induction h with
  | empty q =>
    intro v hv
    simpa only [empty_seq] using hv
  | letter q a => exact grammarDelta_sound
  | seq _ _ ih jh =>
    intro v hv
    rw [seq_assoc]
    exact ih (jh hv)
  | fork _ _ hr _ hs ih jh =>
    intro w hw
    exact grammarFork_sound (by simpa only [seq_empty] using ih hr)
      (by simpa only [seq_empty] using jh hs) hw

private theorem grammarTrace_complete {N α : Type*} [Fintype N] [DecidableEq (Term N α)]
    {G : Grammar N α} {t : Term N α} {u : Pom α} (h : G.Derives t u) :
    ∀ ht : t ∈ grammarTerms G, u ∈ (grammarPA G (grammarTerms G)).language (.term ⟨t, ht⟩) := by
  let A := grammarPA G (grammarTerms G)
  have finish_final : GrammarState.finish ∈ A.final := rfl
  induction h with
  | empty =>
    intro ht
    exact ⟨.term ⟨_, ht⟩, Grammar.Derives.empty, .empty _⟩
  | letter a =>
    intro ht
    refine ⟨.finish, finish_final, ?_⟩
    have hδ : A.delta (.term ⟨.letter a, ht⟩) a = .finish := by simp [A, grammarPA, grammarDelta]
    rw [← hδ]
    exact .letter _ _
  | @rule n t u hr _ ih =>
    intro hn
    let rhs : {t // t ∈ grammarTerms G} := ⟨t, rhs_mem_grammarTerms hr⟩
    obtain ⟨r, hrf, htr⟩ := ih rhs.property
    have hγ : A.gamma (.term ⟨.var n, hn⟩) (.choose rhs) .finish = .term rhs := by
      simp [A, grammarPA, grammarFork, rhs, hr]
    have hstep : A.Trace (.term ⟨.var n, hn⟩) empty (.term rhs) := by
      rw [← hγ, ← empty_par (empty : Pom α)]
      exact .fork _ (.empty _) rfl (.empty _) finish_final
    exact ⟨r, hrf, by simpa only [empty_seq] using hstep.seq htr⟩
  | @seq t v u w _ _ ih jh =>
    intro ht
    have hclosure := subterms_subset_grammarTerms ht
    have hl : t ∈ grammarTerms G :=
      hclosure (Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_subterms_self t)))
    have hr : v ∈ grammarTerms G :=
      hclosure (Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_subterms_self v)))
    obtain ⟨p, hp, hleft⟩ := ih hl
    obtain ⟨q, hq, hright⟩ := jh hr
    have hγ : A.gamma (.term ⟨.seq t v, ht⟩) (.term ⟨t, hl⟩) .finish = .term ⟨v, hr⟩ := by
      simp [A, grammarPA, grammarFork, hr]
    have hstep : A.Trace (.term ⟨.seq t v, ht⟩) u (.term ⟨v, hr⟩) := by
      rw [← hγ, ← par_empty u]
      exact .fork _ hleft hp (.empty _) finish_final
    exact ⟨q, hq, hstep.seq hright⟩
  | @par t v u w _ _ ih jh =>
    intro ht
    have hclosure := subterms_subset_grammarTerms ht
    have hl : t ∈ grammarTerms G :=
      hclosure (Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_subterms_self t)))
    have hr : v ∈ grammarTerms G :=
      hclosure (Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_subterms_self v)))
    obtain ⟨p, hp, hleft⟩ := ih hl
    obtain ⟨q, hq, hright⟩ := jh hr
    have hγ : A.gamma (.term ⟨.par t v, ht⟩) (.term ⟨t, hl⟩) (.term ⟨v, hr⟩) = .finish := by
      simp [A, grammarPA, grammarFork]
    refine ⟨.finish, finish_final, ?_⟩
    rw [← hγ]
    exact .fork _ hleft hp hright hq

private def reindexPA {Q R α : Type*} (A : PA Q α) (e : Q ≃ R) : PA R α where
  final := e.symm ⁻¹' A.final
  delta q a := e (A.delta (e.symm q) a)
  gamma q r s := e (A.gamma (e.symm q) (e.symm r) (e.symm s))

private theorem reindexPA_trace {Q R α : Type*} (A : PA Q α) (e : Q ≃ R)
    {q r : Q} {u : Pom α} (h : A.Trace q u r) :
    (reindexPA A e).Trace (e q) u (e r) := by
  induction h with
  | empty q => exact .empty _
  | letter q a => simpa [reindexPA] using PA.Trace.letter (A := reindexPA A e) (e q) a
  | seq _ _ ih jh => exact .seq ih jh
  | @fork r s r' s' u v q _ hr _ hs ih jh =>
    have hr' : e r' ∈ (reindexPA A e).final := by simpa [reindexPA] using hr
    have hs' : e s' ∈ (reindexPA A e).final := by simpa [reindexPA] using hs
    simpa [reindexPA] using PA.Trace.fork (e q) ih hr' jh hs'

private theorem reindexPA_trace_inv {Q R α : Type*} (A : PA Q α) (e : Q ≃ R)
    {q r : R} {u : Pom α} (h : (reindexPA A e).Trace q u r) :
    A.Trace (e.symm q) u (e.symm r) := by
  induction h with
  | empty q => exact .empty _
  | letter q a =>
    simpa [reindexPA] using PA.Trace.letter (A := A) (e.symm q) a
  | seq _ _ ih jh => exact .seq ih jh
  | fork q _ hr _ hs ih jh =>
    simpa [reindexPA] using PA.Trace.fork (e.symm q) ih hr jh hs

/-- Theorem 6.1, grammar to automaton: every finite context-free pomset grammar is recognized
at some state of an unrestricted finite PA. -/
public theorem exists_finite_pa_of_grammar {α N : Type*} [Finite α] [Finite N]
    (G : Grammar N α) : ∃ (n : ℕ) (A : PA (Fin n) α) (q : Fin n), A.language q = G.language
    := by
  classical
  let _ := Fintype.ofFinite N
  let terms := grammarTerms G
  let A := grammarPA G terms
  let q : States terms := .term ⟨.var G.start, var_mem_grammarTerms G G.start⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (States terms)
  refine ⟨n, reindexPA A e, e q, Set.ext fun u => ?_⟩
  constructor
  · rintro ⟨r, hr, h⟩
    have h' : A.Trace q u (e.symm r) := by
      simpa only [Equiv.symm_apply_apply] using reindexPA_trace_inv A e h
    exact (seq_empty u) ▸ grammarTrace_sound h' hr
  · intro h
    obtain ⟨r, hr, htr⟩ := grammarTrace_complete h (var_mem_grammarTerms G G.start)
    refine ⟨e r, ?_, reindexPA_trace A e htr⟩
    simpa [reindexPA] using hr

end Cslib.Pomset
