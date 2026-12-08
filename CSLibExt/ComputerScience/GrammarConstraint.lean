/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.GrammarConstraint
public import CSLibExt.Computability.Languages.ContextFree.Yields
public import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# GRAMMAR and REGULAR constraints

The existing constraint API uses `Fin n` for distinct positions, `List.ofFn` for the ordered
assignment word, and finite domains. The partial automata below reject undefined runs.
Their transition tables are finite and exact; this supplies the finite-transition assumption
needed for a finite grammar without requiring the whole terminal type to be finite.
-/

public section

namespace Cslib.Algorithms.Lean.GrammarConstraint

/-- An automaton with a partial deterministic transition function. Finiteness of its states
is required in `grammar_regular_constraints`. -/
structure PartialDFA (α : Type*) (σ : Type) where
  step : σ → α → Option σ
  start : σ
  accept : Set σ

/-- Run a partial automaton from a state; an undefined transition rejects the entire run. -/
def PartialDFA.evalFrom {α : Type*} {σ : Type} (M : PartialDFA α σ) (q : σ)
    (w : List α) : Option σ :=
  w.foldl (fun state a => state.bind (fun q' => M.step q' a)) (some q)

/-- The words whose defined run ends in an accepting state. -/
def PartialDFA.accepts {α : Type*} {σ : Type} (M : PartialDFA α σ) : Language α :=
  {w | ∃ q ∈ M.accept, M.evalFrom M.start w = some q}

/-- Complete a partial automaton with the fresh, nonaccepting sink `none`. -/
def PartialDFA.complete {α : Type*} {σ : Type} (M : PartialDFA α σ) : DFA α (Option σ) where
  step state a := state.bind (fun q => M.step q a)
  start := some M.start
  accept := Option.some '' M.accept

/-- Strict right-linearity: every production is `A → aB` or `A → a`. -/
def IsStrictRightLinear {α : Type*} (G : ContextFreeGrammar α) : Prop :=
  ∀ r ∈ G.rules,
    (∃ a B, r.output = [Symbol.terminal a, Symbol.nonterminal B]) ∨
      (∃ a, r.output = [Symbol.terminal a])

/-- Number of productions, the size convention used by Quimper and Walsh for CNF grammars. -/
def productionCount {α : Type*} (G : ContextFreeGrammar α) : ℕ :=
  G.rules.card

/-- Sum of left- and right-hand-side lengths, the grammar size of Katsirelos et al.
for grammars without empty productions. Each left-hand side has length one. -/
def symbolSize {α : Type*} (G : ContextFreeGrammar α) : ℕ :=
  G.rules.sum fun r => 1 + r.output.length

/-- A continuing production for each table entry and a terminating production for each
entry whose destination accepts. Under an exact transition table these are the page's
epsilon-free regular grammar, with the original states as nonterminals. -/
noncomputable def PartialDFA.transitionGrammar {α : Type*} {σ : Type} (M : PartialDFA α σ)
    (transitions : Finset (σ × α × σ)) : ContextFreeGrammar α := by
  classical
  exact {
    NT := σ
    initial := M.start
    rules :=
      (transitions.image fun t =>
        (⟨t.1, [Symbol.terminal t.2.1, Symbol.nonterminal t.2.2]⟩ : ContextFreeRule α σ)) ∪
      ((transitions.filter fun t => t.2.2 ∈ M.accept).image fun t =>
        (⟨t.1, [Symbol.terminal t.2.1]⟩ : ContextFreeRule α σ)) }

/-- Empty run stays at the start state. -/
private theorem evalFrom_nil {α : Type*} {σ : Type} (M : PartialDFA α σ) (q : σ) :
    M.evalFrom q [] = some q :=
  rfl

/-- A rejected run stays rejected. -/
private theorem foldl_none {α : Type*} {σ : Type} (M : PartialDFA α σ) (w : List α) :
    w.foldl (fun state a => state.bind (fun q' => M.step q' a)) none = none := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa using ih

/-- Run split over append. -/
private theorem evalFrom_append {α : Type*} {σ : Type} (M : PartialDFA α σ) (q : σ)
    (u v : List α) :
    M.evalFrom q (u ++ v) = (M.evalFrom q u).bind (fun q' => M.evalFrom q' v) := by
  unfold PartialDFA.evalFrom
  rw [List.foldl_append]
  cases h : List.foldl (fun state a => state.bind (fun q' => M.step q' a)) (some q) u with
  | none =>
    simp only [Option.bind_none]
    exact foldl_none M v
  | some q' =>
    rfl

/-- Single-letter run is one transition. -/
private theorem evalFrom_singleton {α : Type*} {σ : Type} (M : PartialDFA α σ) (q : σ)
    (a : α) : M.evalFrom q [a] = M.step q a := by
  unfold PartialDFA.evalFrom
  simp

/-- Cons run through a defined transition. -/
private theorem evalFrom_cons_of_step {α : Type*} {σ : Type} (M : PartialDFA α σ)
    {q q' : σ} {a : α} {w : List α} (h : M.step q a = some q') :
    M.evalFrom q (a :: w) = M.evalFrom q' w := by
  have happ := evalFrom_append M q [a] w
  simp only [evalFrom_singleton] at happ
  rw [h] at happ
  simpa using happ

/-- Cons run through an undefined transition rejects. -/
private theorem evalFrom_cons_of_step_none {α : Type*} {σ : Type} (M : PartialDFA α σ)
    {q : σ} {a : α} {w : List α} (h : M.step q a = none) :
    M.evalFrom q (a :: w) = none := by
  have happ := evalFrom_append M q [a] w
  simp only [evalFrom_singleton] at happ
  rw [h] at happ
  simpa using happ

/-- Completion runs like the partial automaton on defined states. -/
private theorem complete_evalFrom_some {α : Type*} {σ : Type} (M : PartialDFA α σ)
    (q : σ) (w : List α) : M.complete.evalFrom (some q) w = M.evalFrom q w :=
  rfl

/-- Completion rejects from the sink. -/
private theorem complete_evalFrom_none {α : Type*} {σ : Type} (M : PartialDFA α σ)
    (w : List α) : M.complete.evalFrom none w = none := by
  have hstep : ∀ a : α, M.complete.step none a = none := fun _ => rfl
  unfold DFA.evalFrom
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldl_cons, hstep, ih]

/-- Completion preserves the accepted language. -/
private theorem complete_accepts_eq {α : Type*} {σ : Type} (M : PartialDFA α σ) :
    M.complete.accepts = M.accepts := by
  apply Set.ext
  intro w
  unfold PartialDFA.accepts DFA.accepts DFA.acceptsFrom
  change M.complete.evalFrom M.complete.start w ∈ M.complete.accept ↔ _
  have hstart : M.complete.start = some M.start := rfl
  have haccept : M.complete.accept = Option.some '' M.accept := rfl
  rw [hstart, haccept, complete_evalFrom_some]
  constructor
  · intro hw
    obtain ⟨q, hqmem, hqeq⟩ := (Set.mem_image _ _ _).mp hw
    exact ⟨q, hqmem, hqeq.symm⟩
  · rintro ⟨q, hqmem, hqeq⟩
    rw [hqeq]
    exact (Set.mem_image _ _ _).mpr ⟨q, hqmem, rfl⟩

/-- Strict right-linear rules have nonempty output. -/
private theorem output_ne_nil_of_strictRightLinear {α : Type*} {G : ContextFreeGrammar α}
    (hG : IsStrictRightLinear G) {r : ContextFreeRule α G.NT} (hr : r ∈ G.rules) :
    r.output ≠ [] := by
  rcases hG r hr with ⟨a, B, heq⟩ | ⟨a, heq⟩
  · rw [heq]
    exact List.cons_ne_nil _ _
  · rw [heq]
    exact List.cons_ne_nil _ _

/-- Empty form yields only the empty word. -/
private theorem yields_nil_iff {α : Type*} {G : ContextFreeGrammar α} {w : List α} :
    Cslib.Language.Yields G [] w ↔ w = [] := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Cslib.Language.Yields.nil

/-- Nonempty forms yield nonempty words under strict right-linearity. -/
private theorem yields_word_ne_nil_of_form_ne_nil {α : Type*} {G : ContextFreeGrammar α}
    (hG : IsStrictRightLinear G) {u : List (Symbol α G.NT)} {w : List α}
    (h : Cslib.Language.Yields G u w) : u ≠ [] → w ≠ [] := by
  induction h with
  | nil => intro hu; exact absurd rfl hu
  | terminal a _ _ => intro _; exact List.cons_ne_nil _ _
  | nonterminal hr _ _ ih_out _ =>
    intro _
    have hout_ne : _ ≠ ([] : List (Symbol α G.NT)) :=
      output_ne_nil_of_strictRightLinear hG hr
    have hw₁_ne : _ ≠ ([] : List α) := ih_out hout_ne
    exact fun heq => hw₁_ne (List.append_eq_nil_iff.mp heq).1

/-- Strict right-linear grammars do not generate the empty word. -/
private theorem empty_not_mem_of_strictRightLinear {α : Type*} (G : ContextFreeGrammar α)
    (hG : IsStrictRightLinear G) : ([] : List α) ∉ G.language := by
  intro hmem
  rw [Cslib.Language.mem_language_iff_yields] at hmem
  exact yields_word_ne_nil_of_form_ne_nil hG hmem (List.cons_ne_nil _ _) rfl

open scoped Classical in
/-- Rules of the transition grammar. -/
private theorem transitionGrammar_rules {α : Type*} {σ : Type} (M : PartialDFA α σ)
    (transitions : Finset (σ × α × σ)) :
    (M.transitionGrammar transitions).rules =
      (transitions.image fun t =>
        (⟨t.1, [Symbol.terminal t.2.1, Symbol.nonterminal t.2.2]⟩ :
          ContextFreeRule α (M.transitionGrammar transitions).NT)) ∪
      ((transitions.filter fun t => t.2.2 ∈ M.accept).image fun t =>
        (⟨t.1, [Symbol.terminal t.2.1]⟩ :
          ContextFreeRule α (M.transitionGrammar transitions).NT)) :=
  rfl

open scoped Classical in
/-- Transition grammars are strict right-linear. -/
private theorem transitionGrammar_strictRightLinear {α : Type*} {σ : Type}
    (M : PartialDFA α σ) (transitions : Finset (σ × α × σ)) :
    IsStrictRightLinear (M.transitionGrammar transitions) := by
  intro r hr
  rw [transitionGrammar_rules] at hr
  rcases Finset.mem_union.mp hr with hr | hr
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
    exact Or.inl ⟨t.2.1, t.2.2, rfl⟩
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
    exact Or.inr ⟨t.2.1, rfl⟩

open scoped Classical in
/-- Production count bound. -/
private theorem transitionGrammar_productionCount_le {α : Type*} {σ : Type}
    (M : PartialDFA α σ) (transitions : Finset (σ × α × σ)) :
    productionCount (M.transitionGrammar transitions) ≤ 2 * transitions.card := by
  unfold productionCount
  rw [transitionGrammar_rules]
  rw [Nat.two_mul]
  apply le_trans (Finset.card_union_le _ _)
  apply add_le_add
  · exact Finset.card_image_le
  · apply le_trans Finset.card_image_le
    exact Finset.card_filter_le _ _

open scoped Classical in
/-- Symbol size bound. -/
private theorem transitionGrammar_symbolSize_le {α : Type*} {σ : Type}
    (M : PartialDFA α σ) (transitions : Finset (σ × α × σ)) :
    symbolSize (M.transitionGrammar transitions) ≤ 5 * transitions.card := by
  unfold symbolSize
  change ((transitions.image fun t =>
    (⟨t.1, [Symbol.terminal t.2.1, Symbol.nonterminal t.2.2]⟩ : ContextFreeRule α σ)) ∪
    ((transitions.filter fun t => t.2.2 ∈ M.accept).image fun t =>
      (⟨t.1, [Symbol.terminal t.2.1]⟩ : ContextFreeRule α σ))).sum
      (fun r => 1 + r.output.length) ≤ 5 * transitions.card
  have hdisj : Disjoint
      (transitions.image fun t =>
        (⟨t.1, [Symbol.terminal t.2.1, Symbol.nonterminal t.2.2]⟩ : ContextFreeRule α σ))
      ((transitions.filter fun t => t.2.2 ∈ M.accept).image fun t =>
        (⟨t.1, [Symbol.terminal t.2.1]⟩ : ContextFreeRule α σ)) := by
    rw [Finset.disjoint_left]
    intro r hrA hrB
    obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp hrA
    obtain ⟨t2, _, heq⟩ := Finset.mem_image.mp hrB
    have hout := congrArg ContextFreeRule.output heq
    have hlen := congrArg List.length hout
    simp at hlen
  rw [Finset.sum_union hdisj]
  have hA : ((transitions.image fun t =>
      (⟨t.1, [Symbol.terminal t.2.1, Symbol.nonterminal t.2.2]⟩ : ContextFreeRule α σ)).sum
      (fun r => 1 + r.output.length)) ≤ 3 * transitions.card := by
    have hle : ∀ r ∈ (transitions.image fun t =>
        (⟨t.1, [Symbol.terminal t.2.1, Symbol.nonterminal t.2.2]⟩ : ContextFreeRule α σ)),
        (fun r : ContextFreeRule α σ => 1 + r.output.length) r ≤ 3 := by
      intro r hr
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
      simp
    have hsum := Finset.sum_le_card_nsmul _ _ 3 hle
    simp only [Nat.nsmul_eq_mul] at hsum
    have hcard := Finset.card_image_le (s := transitions) (f := fun t : σ × α × σ =>
      (⟨t.1, [Symbol.terminal t.2.1, Symbol.nonterminal t.2.2]⟩ : ContextFreeRule α σ))
    omega
  have hB : (((transitions.filter fun t => t.2.2 ∈ M.accept).image fun t =>
      (⟨t.1, [Symbol.terminal t.2.1]⟩ : ContextFreeRule α σ)).sum
      (fun r => 1 + r.output.length)) ≤ 2 * transitions.card := by
    have hle : ∀ r ∈ ((transitions.filter fun t => t.2.2 ∈ M.accept).image fun t =>
        (⟨t.1, [Symbol.terminal t.2.1]⟩ : ContextFreeRule α σ)),
        (fun r : ContextFreeRule α σ => 1 + r.output.length) r ≤ 2 := by
      intro r hr
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
      simp
    have hsum := Finset.sum_le_card_nsmul _ _ 2 hle
    simp only [Nat.nsmul_eq_mul] at hsum
    have hcard1 := Finset.card_image_le
      (s := transitions.filter fun t : σ × α × σ => t.2.2 ∈ M.accept)
      (f := fun t : σ × α × σ =>
        (⟨t.1, [Symbol.terminal t.2.1]⟩ : ContextFreeRule α σ))
    have hcard2 := Finset.card_filter_le transitions
      (fun t : σ × α × σ => t.2.2 ∈ M.accept)
    omega
  omega

/-- Words accepted from a state. -/
private def acceptsFromValuation {α : Type*} {σ : Type} (M : PartialDFA α σ) :
    σ → Language α :=
  fun q => {w | ∃ q' ∈ M.accept, M.evalFrom q w = some q'}

open scoped Classical in
/-- The accepted-from assignment is a valuation of the transition grammar. -/
private theorem isValuation_acceptsFrom {α : Type*} {σ : Type} (M : PartialDFA α σ)
    (transitions : Finset (σ × α × σ))
    (htransitions : ∀ q a q', (q, a, q') ∈ transitions ↔ M.step q a = some q') :
    Cslib.Language.IsValuation (M.transitionGrammar transitions)
      (acceptsFromValuation M) := by
  change ∀ r ∈ ((transitions.image fun t =>
      (⟨t.1, [Symbol.terminal t.2.1, Symbol.nonterminal t.2.2]⟩ : ContextFreeRule α σ)) ∪
    ((transitions.filter fun t => t.2.2 ∈ M.accept).image fun t =>
      (⟨t.1, [Symbol.terminal t.2.1]⟩ : ContextFreeRule α σ))),
    Cslib.Language.evalForm (acceptsFromValuation M) r.output ≤
      acceptsFromValuation M r.input
  intro r hr
  rcases Finset.mem_union.mp hr with hr | hr
  · obtain ⟨t, htmem, rfl⟩ := Finset.mem_image.mp hr
    have hstep : M.step t.1 t.2.1 = some t.2.2 :=
      (htransitions t.1 t.2.1 t.2.2).mp htmem
    intro w hw
    simp only [Cslib.Language.evalForm_cons, Cslib.Language.evalSymbol_terminal,
      Cslib.Language.evalSymbol_nonterminal, Cslib.Language.evalForm_nil] at hw
    obtain ⟨x, hx, y, hy, hxy⟩ := Language.mem_mul.mp hw
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Language.mem_mul.mp hy
    subst hx
    have hy2_eq : y2 = [] := by simpa using hy2
    subst hy2_eq
    simp only [List.append_nil] at hy12
    subst hy12
    simp only [List.singleton_append] at hxy
    subst hxy
    obtain ⟨q', hq'mem, hq'eq⟩ := hy1
    have heq := evalFrom_cons_of_step M hstep (w := y1)
    change ∃ q'' ∈ M.accept, M.evalFrom t.1 (t.2.1 :: y1) = some q''
    exact ⟨q', hq'mem, heq.trans hq'eq⟩
  · obtain ⟨t, htmem, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨httrans, htacc⟩ := Finset.mem_filter.mp htmem
    have hstep : M.step t.1 t.2.1 = some t.2.2 :=
      (htransitions t.1 t.2.1 t.2.2).mp httrans
    intro w hw
    simp only [Cslib.Language.evalForm_cons, Cslib.Language.evalSymbol_terminal,
      Cslib.Language.evalForm_nil] at hw
    obtain ⟨x, hx, y, hy, hxy⟩ := Language.mem_mul.mp hw
    subst hx
    have hy_eq : y = [] := by simpa using hy
    subst hy_eq
    simp only [List.append_nil] at hxy
    subst hxy
    have heval : M.evalFrom t.1 [t.2.1] = some t.2.2 := by
      rw [evalFrom_singleton]
      exact hstep
    change ∃ q'' ∈ M.accept, M.evalFrom t.1 [t.2.1] = some q''
    exact ⟨t.2.2, htacc, heval⟩

/-- Accepted words are in the valuation at the start. -/
private theorem mem_accepts_of_mem_transitionGrammar_language {α : Type*} {σ : Type}
    (M : PartialDFA α σ) (transitions : Finset (σ × α × σ))
    (htransitions : ∀ q a q', (q, a, q') ∈ transitions ↔ M.step q a = some q')
    {w : List α} (hmem : w ∈ (M.transitionGrammar transitions).language) :
    w ∈ M.accepts := by
  have hval := isValuation_acceptsFrom M transitions htransitions
  have hle := Cslib.Language.language_le_of_valuation
    (g := M.transitionGrammar transitions) hval
  exact hle hmem

open scoped Classical in
/-- Continuing rules are in the transition grammar. -/
private theorem continuing_mem {α : Type*} {σ : Type} (M : PartialDFA α σ)
    (transitions : Finset (σ × α × σ)) {q : σ} {a : α} {q1 : σ}
    (ht : (q, a, q1) ∈ transitions) :
    (⟨q, [Symbol.terminal a, Symbol.nonterminal q1]⟩ :
      ContextFreeRule α (M.transitionGrammar transitions).NT) ∈
      (M.transitionGrammar transitions).rules := by
  rw [transitionGrammar_rules]
  apply Finset.mem_union.mpr
  left
  apply Finset.mem_image.mpr
  exact ⟨(q, a, q1), ht, rfl⟩

open scoped Classical in
/-- Terminating rules are in the transition grammar. -/
private theorem terminating_mem {α : Type*} {σ : Type} (M : PartialDFA α σ)
    (transitions : Finset (σ × α × σ)) {q : σ} {a : α} {q1 : σ}
    (ht : (q, a, q1) ∈ transitions) (hacc : q1 ∈ M.accept) :
    (⟨q, [Symbol.terminal a]⟩ :
      ContextFreeRule α (M.transitionGrammar transitions).NT) ∈
      (M.transitionGrammar transitions).rules := by
  rw [transitionGrammar_rules]
  apply Finset.mem_union.mpr
  right
  apply Finset.mem_image.mpr
  exact ⟨(q, a, q1), Finset.mem_filter.mpr ⟨ht, hacc⟩, rfl⟩

open scoped Classical in
/-- Accepted nonempty words derive from their start state. -/
private theorem derives_of_evalFrom {α : Type*} {σ : Type} (M : PartialDFA α σ)
    (transitions : Finset (σ × α × σ))
    (htransitions : ∀ q a q', (q, a, q') ∈ transitions ↔ M.step q a = some q')
    (q : σ) (w : List α) :
    ∀ (q' : σ), M.evalFrom q w = some q' → q' ∈ M.accept → w ≠ [] →
      (M.transitionGrammar transitions).Derives [Symbol.nonterminal q]
        (w.map Symbol.terminal) := by
  induction w generalizing q with
  | nil =>
    intro q' _ _ hne
    exact absurd rfl hne
  | cons a w' ih =>
    intro q' heval hacc hne
    cases hstep : M.step q a with
    | none =>
      have hnone := evalFrom_cons_of_step_none M hstep (w := w')
      rw [heval] at hnone
      exact absurd hnone (by simp)
    | some q1 =>
      have heq := evalFrom_cons_of_step M hstep (w := w')
      rw [heval] at heq
      have heval1 : M.evalFrom q1 w' = some q' := heq.symm
      by_cases hw' : w' = []
      · subst hw'
        have hnil : M.evalFrom q1 [] = some q1 := evalFrom_nil M q1
        rw [heval1] at hnil
        have hqq1 : q' = q1 := Option.some_inj.mp hnil
        subst hqq1
        have ht : (q, a, q') ∈ transitions :=
          (htransitions q a q').mpr hstep
        have hmem := terminating_mem M transitions ht hacc
        have hprod : (M.transitionGrammar transitions).Produces [Symbol.nonterminal q]
            [Symbol.terminal a] :=
          ⟨⟨q, [Symbol.terminal a]⟩, hmem, ContextFreeRule.Rewrites.input_output⟩
        simpa using ContextFreeGrammar.Produces.single hprod
      · have hder := ih q1 q' heval1 hacc hw'
        have ht : (q, a, q1) ∈ transitions :=
          (htransitions q a q1).mpr hstep
        have hmem := continuing_mem M transitions ht
        have hprod : (M.transitionGrammar transitions).Produces [Symbol.nonterminal q]
            [Symbol.terminal a, Symbol.nonterminal q1] :=
          ⟨⟨q, [Symbol.terminal a, Symbol.nonterminal q1]⟩, hmem,
            ContextFreeRule.Rewrites.input_output⟩
        have hrefl := ContextFreeGrammar.Derives.refl
          (g := M.transitionGrammar transitions) [Symbol.terminal a]
        have hboth := Cslib.Language.derives_append hrefl hder
        simpa using hprod.trans_derives hboth

/-- Transition grammar generates exactly the nonempty accepted words. -/
private theorem transitionGrammar_language {α : Type*} {σ : Type} (M : PartialDFA α σ)
    (transitions : Finset (σ × α × σ))
    (htransitions : ∀ q a q', (q, a, q') ∈ transitions ↔ M.step q a = some q')
    (w : List α) :
    w ∈ (M.transitionGrammar transitions).language ↔ w ≠ [] ∧ w ∈ M.accepts := by
  constructor
  · intro hmem
    constructor
    · intro heq
      subst heq
      have hstrict := transitionGrammar_strictRightLinear M transitions
      exact empty_not_mem_of_strictRightLinear _ hstrict hmem
    · exact mem_accepts_of_mem_transitionGrammar_language M transitions htransitions hmem
  · rintro ⟨hne, hacc⟩
    obtain ⟨q', hq'mem, hq'eq⟩ := hacc
    rw [ContextFreeGrammar.mem_language_iff]
    exact derives_of_evalFrom M transitions htransitions M.start w q' hq'eq hq'mem hne

/-- Assignment words on nonempty scopes are nonempty. -/
private theorem ofFn_ne_nil {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α) :
    List.ofFn x ≠ [] := by
  intro heq
  have hlen := List.length_ofFn (f := x)
  rw [heq] at hlen
  simp at hlen
  omega

/-- **GRAMMAR and REGULAR constraints.** For a sequence of distinct positions with
finite domains, GRAMMAR (also called CFG) accepts exactly the domain-respecting assignments
whose ordered word is yielded from the start symbol. Its satisfiability is nonemptiness of
the intersection with the domain-product language. On a nonempty scope this is equivalent to
existence of some supported value. Language membership uses
`Cslib.Language.mem_language_iff_yields`.

A finite-state partial DFA accepts exactly defined runs ending in accepting states, and
completion with one nonaccepting sink preserves its language and REGULAR assignments.
Strict right-linear grammars have no empty productions and do not generate the empty word.
For an exact finite table of defined transitions, the transition grammar generates exactly
the nonempty accepted words and preserves satisfaction and support on every nonempty scope.
It has at most twice as many productions and at most five times as many grammar symbols as
defined transitions. The finite-table hypothesis makes explicit the finiteness needed for
the sources' size bounds; the two grammar size conventions remain distinct.

Sources: Quimper and Walsh, *Decomposing global grammar constraints*, CP 2007, §2,
pp. 591–592, doi:10.1007/978-3-540-74970-7_42; Katsirelos, Maneth, Narodytska and Walsh,
*Restricted global grammar constraints*, CP 2009, §§2–3, Definition 1 and Proposition 1,
doi:10.1007/978-3-642-04244-7_40, https://arxiv.org/abs/0906.5233v1; van Hoeve and Katriel,
*Global constraints*, Handbook of Constraint Programming (2006), author-copy §7.2.7,
Definition 3, doi:10.1016/S1574-6526(06)80010-6. -/
public theorem grammar_regular_constraints {α : Type*} {σ : Type} [Finite σ]
    (M : PartialDFA α σ) (transitions : Finset (σ × α × σ))
    (htransitions : ∀ q a q', (q, a, q') ∈ transitions ↔ M.step q a = some q') :
    (∀ (G : ContextFreeGrammar α) (n : ℕ) (domains : Fin n → Finset α),
      (∀ x, GrammarSatisfies G domains x ↔
        Cslib.Language.Yields G [Symbol.nonterminal G.initial] (List.ofFn x) ∧
          ∀ i, x i ∈ domains i) ∧
      ((∃ x, GrammarSatisfies G domains x) ↔
        Set.Nonempty (G.language ⊓ domainProduct domains)) ∧
      (0 < n → (Set.Nonempty (G.language ⊓ domainProduct domains) ↔
        ∃ i a, GrammarSupports G domains i a))) ∧
    M.complete.accepts = M.accepts ∧
    (∀ (n : ℕ) (domains : Fin n → Finset α) (x : Fin n → α),
      RegularSatisfies M.complete domains x ↔
        (∃ q ∈ M.accept, M.evalFrom M.start (List.ofFn x) = some q) ∧
          ∀ i, x i ∈ domains i) ∧
    (∀ G : ContextFreeGrammar α, IsStrictRightLinear G →
      (∀ r ∈ G.rules, r.output ≠ []) ∧ ([] : List α) ∉ G.language) ∧
    IsStrictRightLinear (M.transitionGrammar transitions) ∧
    productionCount (M.transitionGrammar transitions) ≤ 2 * transitions.card ∧
    symbolSize (M.transitionGrammar transitions) ≤ 5 * transitions.card ∧
    (∀ w, w ∈ (M.transitionGrammar transitions).language ↔
      w ≠ [] ∧ w ∈ M.accepts) ∧
    (∀ (n : ℕ), 0 < n → ∀ (domains : Fin n → Finset α),
      (∀ x, GrammarSatisfies (M.transitionGrammar transitions) domains x ↔
        RegularSatisfies M.complete domains x) ∧
      ∀ i a, GrammarSupports (M.transitionGrammar transitions) domains i a ↔
        RegularSupports M.complete domains i a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G n domains
    refine ⟨?_, ?_, ?_⟩
    · intro x
      change (List.ofFn x ∈ G.language ∧ ∀ i, x i ∈ domains i) ↔ _
      rw [Cslib.Language.mem_language_iff_yields]
    · exact grammar_exists_satisfies_iff_inter_nonempty G domains
    · intro hn
      exact grammar_inter_nonempty_iff_exists_support G domains hn
  · exact complete_accepts_eq M
  · intro n domains x
    change (List.ofFn x ∈ M.complete.accepts ∧ ∀ i, x i ∈ domains i) ↔ _
    rw [complete_accepts_eq]
    rfl
  · intro G hG
    constructor
    · intro r hr
      exact output_ne_nil_of_strictRightLinear hG hr
    · exact empty_not_mem_of_strictRightLinear G hG
  · exact transitionGrammar_strictRightLinear M transitions
  · exact transitionGrammar_productionCount_le M transitions
  · exact transitionGrammar_symbolSize_le M transitions
  · intro w
    exact transitionGrammar_language M transitions htransitions w
  · intro n hn domains
    have hsat : ∀ x, GrammarSatisfies (M.transitionGrammar transitions) domains x ↔
        RegularSatisfies M.complete domains x := by
      intro x
      change (List.ofFn x ∈ (M.transitionGrammar transitions).language ∧
        ∀ i, x i ∈ domains i) ↔
        (List.ofFn x ∈ M.complete.accepts ∧ ∀ i, x i ∈ domains i)
      rw [transitionGrammar_language M transitions htransitions,
        complete_accepts_eq]
      have hne : List.ofFn x ≠ [] := ofFn_ne_nil hn x
      simp [hne]
    constructor
    · exact hsat
    · intro i a
      change (∃ x, GrammarSatisfies (M.transitionGrammar transitions) domains x ∧
        x i = a) ↔
        (∃ x, RegularSatisfies M.complete domains x ∧ x i = a)
      constructor
      · rintro ⟨x, hx, heq⟩
        exact ⟨x, (hsat x).mp hx, heq⟩
      · rintro ⟨x, hx, heq⟩
        exact ⟨x, (hsat x).mpr hx, heq⟩

end Cslib.Algorithms.Lean.GrammarConstraint
