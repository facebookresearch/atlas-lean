/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Cheminformatics.ValenceMolecularGraph
public import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.BooleanAlgebra

/-!
# The SELFIES chain-derivation grammar

Atom symbols select productions; they are not the terminal words parsed by the grammar.
The finite type `P` indexes the chosen atom spellings, `typeOf : P → A` names their atom
types, and `name : P → String` gives their atom parts. This explicitly fixes a finite
atom-symbol alphabet, independently of the finite atom-type universe: finiteness of `A`
alone would not make an unrestricted collection of spellings finite.

Terminals are SMILES characters. `none` is the start nonterminal; `some j` is `X_(j+1)`.
There is no `X_0` nonterminal.

This is the chain layer of the later library grammar. Branch and ring symbols, argument
consumption, recursion, restoration of a parent site, and deferred ring-budget updates
are outside its alphabet and transition relation. Budgets have the meaning used by
`MolecularGraph.IsAdmissible`; no assertion about chemical stability or SMILES syntactic
validity is made here.

This module proves `selfies_chain_grammar_wanted`: the budget-indexed nonterminals and
selected productions above, the at-most-one-nonterminal invariant of productions and
reachable forms, determinism of queue steps, unique stopped executions of finite queues,
and generation of queue results by the grammar.

Source: Alston Lo et al., *Recent advances in the self-referencing embedded strings
(SELFIES) library*, Digital Discovery 2 (2023), 897–908, §§3.2–3.3, equations (8)–(13),
[doi:10.1039/d3dd00044c](https://doi.org/10.1039/d3dd00044c). This is the later library
chain grammar, not the different supplementary production system of the 2020 paper.
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.SelfiesChainGrammarWanted

open ValenceMolecularGraph

/-- The five bond parts of a SELFIES atom symbol: no bond symbol (`implicit`), `=` (`double`),
`#` (`triple`), `/` (`forward`) and `\` (`backward`). -/
inductive BondPart where
  | implicit | double | triple | forward | backward
  deriving DecidableEq

instance : Fintype BondPart where
  elems := {.implicit, .double, .triple, .forward, .backward}
  complete b := by cases b <;> simp

/-- The bond order `d(β)` of a bond part `β`, using the molecular-graph prerequisite's bond
orders: `implicit`, `forward` (`/`) and `backward` (`\`) have order 1, `double` (`=`) has
order 2 and `triple` (`#`) has order 3. -/
def BondPart.order (b : BondPart) : BondOrder :=
  match b with
  | .implicit | .forward | .backward => .single
  | .double => .double
  | .triple => .triple

/-- The original SMILES spelling of a bond part: the empty word for `implicit`, `=` for
`double`, `#` for `triple`, `/` for `forward` and `\` for `backward`, so directional single
bonds keep their symbol. -/
def BondPart.spelling (b : BondPart) : List Char :=
  match b with
  | .implicit => []
  | .double => ['=']
  | .triple => ['#']
  | .forward => ['/']
  | .backward => ['\\']

/-- The spelling `β↓(n)` of the bond part `β` demoted to order `n`: the spelling of `β` itself
when `n = d(β)`, the empty word when `n = 1 ≠ d(β)`, and `=` otherwise, in particular when
`n = 2 ≠ d(β)`. The chain productions use it only with `1 ≤ n ≤ d(β)`. -/
def BondPart.demote (b : BondPart) (n : ℕ) : List Char :=
  if n = b.order.val then b.spelling else if n = 1 then [] else ['=']

/-- The SMILES organic subset: the ten element symbols B, C, N, O, S, P, F, Cl, Br and I. -/
def organicSubset : Finset String :=
  {"B", "C", "N", "O", "S", "P", "F", "Cl", "Br", "I"}

/-- Render an atom part without brackets exactly when it belongs to the organic subset. -/
def renderAtom (s : String) : List Char :=
  if s ∈ organicSubset then s.toList else '[' :: s.toList ++ [']']

/-- The largest atom-type budget `max_t ν(t)`; it is `0` when there are no atom types. -/
def maxBudget {A : Type} [Fintype A] (ν : A → ℕ) : ℕ :=
  Finset.univ.sup ν

/-- Exactly `S, X_1, …, X_m`, with `none` representing `S`. -/
abbrev Nonterminal (m : ℕ) := Option (Fin m)

/-- The continuation `X_n`, with `X_0` represented by the empty word. -/
def continuation (m n : ℕ) (h : n ≤ m) : List (Symbol Char (Nonterminal m)) :=
  match n with
  | 0 => []
  | k + 1 => [.nonterminal (some ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) h⟩)]

/-- The production that the queued symbol `[βα]` selects at the nonterminal `n`. Here `β` is
a bond part, `α` an atom spelling of type `t` with budget `ℓ = ν(t)`, `α̃` its rendering
(`renderAtom`) and `X_k` the continuation (`X_0` is the empty word). At the start symbol `S`
the production is `S → α̃ X_ℓ`. At `X_i` (`n = some j`, `i = j + 1`) it is
`X_i → β↓(d₀) α̃ X_{ℓ−d₀}` with `d₀ = min(ℓ, i, d(β))` when `ℓ > 0`, and `X_i → ε` when
`ℓ = 0`; `β↓(d₀)` is `BondPart.demote β d₀`. -/
def selectedRule {A P : Type} [Fintype A] (ν : A → ℕ) (typeOf : P → A)
    (name : P → String) (n : Nonterminal (maxBudget ν)) (s : BondPart × P) :
    ContextFreeRule Char (Nonterminal (maxBudget ν)) :=
  let ℓ := ν (typeOf s.2)
  let hℓ : ℓ ≤ maxBudget ν := Finset.le_sup (Finset.mem_univ (typeOf s.2))
  let atom := (renderAtom (name s.2)).map Symbol.terminal
  ⟨n, match n with
    | none => atom ++ continuation (maxBudget ν) ℓ hℓ
    | some j =>
      if ℓ = 0 then [] else
        let d₀ := min (min ℓ (j.val + 1)) s.1.order.val
        (s.1.demote d₀).map Symbol.terminal ++ atom ++
          continuation (maxBudget ν) (ℓ - d₀) ((Nat.sub_le ℓ d₀).trans hℓ)⟩

/-- The finite context-free grammar consisting exactly of the selected chain productions. -/
noncomputable def chainGrammar {A P : Type} [Fintype A] [Fintype P] (ν : A → ℕ)
    (typeOf : P → A) (name : P → String) : ContextFreeGrammar Char where
  NT := Nonterminal (maxBudget ν)
  initial := none
  rules := (Finset.univ : Finset (Nonterminal (maxBudget ν) × (BondPart × P))).image
    (fun (n, s) => selectedRule ν typeOf name n s)

/-- The list of nonterminal occurrences in an arbitrary sentential form. -/
def nonterminals {N : Type} (w : List (Symbol Char N)) : List N :=
  w.filterMap (fun x => match x with
    | .terminal _ => none
    | .nonterminal n => some n)

/-- One queue step pops its head and applies its selected rule at the unique nonterminal. -/
inductive QueueStep {A P : Type} [Fintype A] (ν : A → ℕ) (typeOf : P → A)
    (name : P → String) :
    (List (BondPart × P) × List (Symbol Char (Nonterminal (maxBudget ν)))) →
    (List (BondPart × P) × List (Symbol Char (Nonterminal (maxBudget ν)))) → Prop where
  | pop (s : BondPart × P) (q : List (BondPart × P))
      (w v : List (Symbol Char (Nonterminal (maxBudget ν))))
      (n : Nonterminal (maxBudget ν)) (hn : nonterminals w = [n])
      (hr : (selectedRule ν typeOf name n s).Rewrites w v) :
      QueueStep ν typeOf name (s :: q, w) (q, v)

/-- A configuration, a queue with a sentential form, is stopped when its queue is empty or its
sentential form contains no nonterminal. -/
def Stopped {P N : Type} (c : List (BondPart × P) × List (Symbol Char N)) : Prop :=
  c.1 = [] ∨ nonterminals c.2 = []

/-- Listing the nonterminals of a concatenated sentential form concatenates the listings. -/
private theorem nonterminals_append {N : Type} (a b : List (Symbol Char N)) :
    nonterminals (a ++ b) = nonterminals a ++ nonterminals b :=
  List.filterMap_append

/-- A word of terminal symbols lists no nonterminals. -/
private theorem nonterminals_map_terminal {N : Type} (l : List Char) :
    nonterminals (l.map (Symbol.terminal : Char → Symbol Char N)) = [] := by
  simp [nonterminals]

/-- A leading terminal symbol does not change the listed nonterminals. -/
private theorem nonterminals_cons_terminal {N : Type} (t : Char) (w : List (Symbol Char N)) :
    nonterminals (.terminal t :: w) = nonterminals w := by simp [nonterminals]

/-- The continuation after an emitted atom lists at most one nonterminal. -/
private theorem continuation_length (m n : ℕ) (h : n ≤ m) :
    (nonterminals (continuation m n h)).length ≤ 1 := by
  cases n with
  | zero => simp [continuation, nonterminals]
  | succ k => simp [continuation, nonterminals]

/-- If a word with one distinguished symbol has length at most one, both sides are empty. -/
private theorem parts_empty_of_length {α : Type} {a b : List α} {x : α}
    (h : (a ++ [x] ++ b).length ≤ 1) : a = [] ∧ b = [] := by
  simp only [List.length_append, List.length_cons, List.length_nil] at h
  have ha : a.length = 0 := by omega
  have hb : b.length = 0 := by omega
  exact ⟨List.length_eq_zero_iff.mp ha, List.length_eq_zero_iff.mp hb⟩

/-- Every selected production lists at most one nonterminal on its right-hand side. -/
private theorem selectedRule_output_length {A P : Type} [Fintype A] (ν : A → ℕ)
    (typeOf : P → A) (name : P → String) (n : Nonterminal (maxBudget ν)) (s : BondPart × P) :
    (nonterminals (selectedRule ν typeOf name n s).output).length ≤ 1 := by
  cases n with
  | none =>
    simp only [selectedRule, nonterminals_append, nonterminals_map_terminal, List.nil_append]
    exact continuation_length _ _ _
  | some j =>
    simp only [selectedRule]
    split
    · simp [nonterminals]
    · simp only [nonterminals_append, nonterminals_map_terminal, List.nil_append]
      exact continuation_length _ _ _

/-- Both sides of a rewrite split of a single-nonterminal word list no nonterminals. -/
private theorem split_parts_empty {N : Type} {n : N} {w p q : List (Symbol Char N)}
    {x : Symbol Char N} (hx : x = .nonterminal n) (hn : nonterminals w = [n])
    (h : w = p ++ [x] ++ q) : nonterminals p = [] ∧ nonterminals q = [] := by
  have heq : nonterminals p ++ [n] ++ nonterminals q = [n] := by
    have h1 := congrArg nonterminals h
    rw [hn] at h1
    simpa [nonterminals_append, hx, nonterminals] using h1.symm
  have hle : (nonterminals p ++ [n] ++ nonterminals q).length ≤ 1 := by
    rw [heq]
    simp
  exact parts_empty_of_length hle

/-- Every symbol of a word listing no nonterminals is a terminal symbol. -/
private theorem mem_of_nonterminals_nil {N : Type} {l : List (Symbol Char N)}
    {y : Symbol Char N} (h : nonterminals l = []) (hm : y ∈ l) : ∃ t : Char, y = .terminal t := by
  induction l with
  | nil => simp at hm
  | cons z zs ih =>
    cases z with
    | terminal t =>
      rw [nonterminals_cons_terminal] at h
      rcases List.mem_cons.mp hm with hterm | hm'
      · exact ⟨t, hterm⟩
      · exact ih h hm'
    | nonterminal n => simp [nonterminals] at h

/-- A rewrite position in a single-nonterminal word is unique: if the word
`p ++ [x] ++ q` lists `[n]` with `x = .nonterminal n` and also splits as
`p' ++ [x] ++ q'`, then `p = p'` and `q = q'`. -/
private theorem split_unique {N : Type} {n : N} {x : Symbol Char N} (hx : x = .nonterminal n)
    {p q p' q' : List (Symbol Char N)}
    (hn : nonterminals (p ++ [x] ++ q) = [n])
    (h : p ++ [x] ++ q = p' ++ [x] ++ q') : p = p' ∧ q = q' := by
  induction p generalizing q p' q' with
  | nil =>
    cases p' with
    | nil => simpa using h
    | cons z ps' =>
      have hn' : nonterminals ((z :: ps') ++ [x] ++ q') = [n] := by rw [← h]; exact hn
      have hfp' := (split_parts_empty hx hn' rfl).1
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨hxz, -⟩ := h
      obtain ⟨t, ht⟩ := mem_of_nonterminals_nil hfp' (List.mem_cons.mpr (Or.inl rfl))
      rw [← hxz, hx] at ht
      cases ht
  | cons y ps ih =>
    cases p' with
    | nil =>
      have hfp := (split_parts_empty hx hn rfl).1
      have hcomb : (y :: ps) ++ [x] ++ q = [] ++ [x] ++ q' := h
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hcomb
      obtain ⟨hyx, -⟩ := hcomb
      obtain ⟨t, ht⟩ := mem_of_nonterminals_nil hfp (List.mem_cons.mpr (Or.inl rfl))
      rw [hyx, hx] at ht
      cases ht
    | cons z ps'' =>
      have hcomb : (y :: ps) ++ [x] ++ q = (z :: ps'') ++ [x] ++ q' := h
      simp only [List.cons_append, List.cons.injEq] at hcomb
      obtain ⟨hyz, htails⟩ := hcomb
      have hfp := (split_parts_empty hx hn rfl).1
      obtain ⟨t, hyt⟩ := mem_of_nonterminals_nil hfp (List.mem_cons.mpr (Or.inl rfl))
      have hn' : nonterminals (ps ++ [x] ++ q) = [n] := by
        have h2 : nonterminals ((y :: ps) ++ [x] ++ q) = [n] := hn
        rw [hyt] at h2
        simpa [nonterminals_append, nonterminals] using h2
      obtain ⟨hps, hq⟩ := ih hn' htails
      subst hyz
      refine ⟨?_, hq⟩
      rw [hps]

/-- A single-nonterminal word splits around its nonterminal. -/
private theorem split_exists {N : Type} {n : N} {w : List (Symbol Char N)}
    (hn : nonterminals w = [n]) : ∃ p q, w = p ++ [.nonterminal n] ++ q := by
  induction w with
  | nil => simp [nonterminals] at hn
  | cons y w' ih =>
    cases y with
    | terminal t =>
      have hn' : nonterminals w' = [n] := by simpa [nonterminals] using hn
      obtain ⟨p, q, hsplit⟩ := ih hn'
      exact ⟨.terminal t :: p, q, by simpa using hsplit⟩
    | nonterminal m =>
      have hm : m = n ∧ nonterminals w' = [] := by simpa [nonterminals] using hn
      rw [hm.1]
      exact ⟨[], w', by simp⟩

/-- Every selected production is a rule of the chain grammar. -/
private theorem selectedRule_mem_rules {A P : Type} [Fintype A] [Fintype P] (ν : A → ℕ)
    (typeOf : P → A) (name : P → String) (n : Nonterminal (maxBudget ν)) (s : BondPart × P) :
    selectedRule ν typeOf name n s ∈ (chainGrammar ν typeOf name).rules := by
  change selectedRule ν typeOf name n s ∈
    Finset.image (fun (n, s) => selectedRule ν typeOf name n s) Finset.univ
  rw [Finset.mem_image]
  exact ⟨(n, s), Finset.mem_univ _, rfl⟩

/-- Every rule of the chain grammar is a selected production. -/
private theorem mem_rules_selected {A P : Type} [Fintype A] [Fintype P] (ν : A → ℕ)
    (typeOf : P → A) (name : P → String) {r : ContextFreeRule Char (Nonterminal (maxBudget ν))}
    (hr : r ∈ (chainGrammar ν typeOf name).rules) :
    ∃ n s, selectedRule ν typeOf name n s = r := by
  change r ∈ Finset.image (fun (n, s) => selectedRule ν typeOf name n s) Finset.univ at hr
  rw [Finset.mem_image] at hr
  obtain ⟨⟨n, s⟩, -, hrs⟩ := hr
  exact ⟨n, s, hrs⟩

/-- Queue steps are deterministic: the successor of a configuration is unique. -/
private theorem step_deterministic {A P : Type} [Fintype A] (ν : A → ℕ) (typeOf : P → A)
    (name : P → String)
    {c c₁ c₂ : List (BondPart × P) × List (Symbol Char (Nonterminal (maxBudget ν)))}
    (h₁ : QueueStep ν typeOf name c c₁) (h₂ : QueueStep ν typeOf name c c₂) : c₁ = c₂ := by
  cases h₁ with
  | pop s q w v n hn hr =>
    cases h₂ with
    | pop s' q' w' v' n' hn' hr' =>
      have hnn : n = n' := by rw [hn] at hn'; simpa using hn'
      rw [← hnn] at hr'
      obtain ⟨p, q'', hpq, hpq'⟩ := ContextFreeRule.Rewrites.exists_parts hr
      obtain ⟨p', q''', hpq2, hpq2'⟩ := ContextFreeRule.Rewrites.exists_parts hr'
      have hx : Symbol.nonterminal (selectedRule ν typeOf name n s).input =
          (.nonterminal n : Symbol Char (Nonterminal (maxBudget ν))) := rfl
      obtain ⟨hpp, hqq⟩ :=
        split_unique hx (by rw [← hpq]; exact hn) (hpq.symm.trans hpq2)
      subst hpp
      subst hqq
      rw [hpq', hpq2']

/-- A queue step requires a nonempty queue. -/
private theorem step_queue_ne_nil {A P : Type} [Fintype A] (ν : A → ℕ) (typeOf : P → A)
    (name : P → String)
    {c d : List (BondPart × P) × List (Symbol Char (Nonterminal (maxBudget ν)))}
    (h : QueueStep ν typeOf name c d) : c.1 ≠ [] := by
  cases h with
  | pop s q w v n hn hr => simp

/-- A queue step requires a nonterminal in the sentential form. -/
private theorem step_form_ne_nil {A P : Type} [Fintype A] (ν : A → ℕ) (typeOf : P → A)
    (name : P → String)
    {c d : List (BondPart × P) × List (Symbol Char (Nonterminal (maxBudget ν)))}
    (h : QueueStep ν typeOf name c d) : nonterminals c.2 ≠ [] := by
  cases h with
  | pop s q w v n hn hr => simp [hn]

/-- A stopped configuration has no queue successor. -/
private theorem no_step_of_stopped {A P : Type} [Fintype A] (ν : A → ℕ) (typeOf : P → A)
    (name : P → String)
    {c d : List (BondPart × P) × List (Symbol Char (Nonterminal (maxBudget ν)))}
    (hs : Stopped c) (h : QueueStep ν typeOf name c d) : False := by
  cases hs with
  | inl hq => exact step_queue_ne_nil ν typeOf name h hq
  | inr hn2 => exact step_form_ne_nil ν typeOf name h hn2

/-- Every queue reaches a stopped configuration from a single-nonterminal form. -/
private theorem exists_stopped {A P : Type} [Fintype A] (ν : A → ℕ) (typeOf : P → A)
    (name : P → String) (q : List (BondPart × P))
    (w : List (Symbol Char (Nonterminal (maxBudget ν)))) (n : Nonterminal (maxBudget ν))
    (hn : nonterminals w = [n]) :
    ∃ c, Relation.ReflTransGen (QueueStep ν typeOf name) (q, w) c ∧ Stopped c := by
  induction q generalizing w n with
  | nil => exact ⟨([], w), Relation.ReflTransGen.refl, Or.inl rfl⟩
  | cons s q ih =>
    obtain ⟨p, q', hsplit⟩ := split_exists hn
    have hstep : QueueStep ν typeOf name (s :: q, w)
        (q, p ++ (selectedRule ν typeOf name n s).output ++ q') :=
      QueueStep.pop s q w _ n hn
        (by rw [hsplit]; exact ContextFreeRule.rewrites_of_exists_parts _ p q')
    have hparts := split_parts_empty rfl hn hsplit
    have hlen := selectedRule_output_length ν typeOf name n s
    match hcase : nonterminals (selectedRule ν typeOf name n s).output with
    | [] =>
      refine ⟨(q, p ++ (selectedRule ν typeOf name n s).output ++ q'),
        Relation.ReflTransGen.single hstep, Or.inr ?_⟩
      simp [nonterminals_append, hparts.1, hparts.2, hcase]
    | [x] =>
      have hnx : nonterminals (p ++ (selectedRule ν typeOf name n s).output ++ q') = [x] := by
        simp [nonterminals_append, hparts.1, hparts.2, hcase]
      obtain ⟨c, hc, hsc⟩ := ih _ x hnx
      exact ⟨c, Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep) hc, hsc⟩
    | x :: y :: ys =>
      rw [hcase] at hlen
      simp at hlen

/-- Stopped configurations reachable from one start are unique. -/
private theorem stopped_unique {A P : Type} [Fintype A] (ν : A → ℕ) (typeOf : P → A)
    (name : P → String) (q : List (BondPart × P))
    (w : List (Symbol Char (Nonterminal (maxBudget ν))))
    (c₁ c₂ : List (BondPart × P) × List (Symbol Char (Nonterminal (maxBudget ν))))
    (h₁ : Relation.ReflTransGen (QueueStep ν typeOf name) (q, w) c₁) (s₁ : Stopped c₁)
    (h₂ : Relation.ReflTransGen (QueueStep ν typeOf name) (q, w) c₂) (s₂ : Stopped c₂) :
    c₁ = c₂ := by
  induction q generalizing w c₁ c₂ with
  | nil =>
    cases Relation.ReflTransGen.cases_head h₁ with
    | inl heq =>
      subst heq
      cases Relation.ReflTransGen.cases_head h₂ with
      | inl heq2 =>
        subst heq2
        rfl
      | inr h =>
        obtain ⟨d, hstep, -⟩ := h
        exact (no_step_of_stopped ν typeOf name (Or.inl rfl) hstep).elim
    | inr h =>
      obtain ⟨d, hstep, -⟩ := h
      exact (no_step_of_stopped ν typeOf name (Or.inl rfl) hstep).elim
  | cons s q ih =>
    cases Relation.ReflTransGen.cases_head h₁ with
    | inl heq =>
      subst heq
      cases Relation.ReflTransGen.cases_head h₂ with
      | inl heq2 =>
        subst heq2
        rfl
      | inr h =>
        obtain ⟨d, hstep, -⟩ := h
        exact (no_step_of_stopped ν typeOf name s₁ hstep).elim
    | inr h =>
      obtain ⟨d₁, hstep₁, hr₁⟩ := h
      cases Relation.ReflTransGen.cases_head h₂ with
      | inl heq2 =>
        subst heq2
        exact (no_step_of_stopped ν typeOf name s₂ hstep₁).elim
      | inr h' =>
        obtain ⟨d₂, hstep₂, hr₂⟩ := h'
        have hdd : d₁ = d₂ := step_deterministic ν typeOf name hstep₁ hstep₂
        subst hdd
        cases hstep₁ with
        | pop s' q' w' v' n' hn' hr' => exact ih v' c₁ c₂ hr₁ s₁ hr₂ s₂

/-- Queue executions stay inside the grammar's derivations. -/
private theorem generates_of_rtc {A P : Type} [Fintype A] [Fintype P] (ν : A → ℕ)
    (typeOf : P → A) (name : P → String) (q : List (BondPart × P))
    (c : List (BondPart × P) × List (Symbol Char (Nonterminal (maxBudget ν))))
    (h : Relation.ReflTransGen (QueueStep ν typeOf name) (q, [.nonterminal none]) c) :
    (chainGrammar ν typeOf name).Generates c.2 := by
  induction h with
  | refl => exact ContextFreeGrammar.Derives.refl _
  | tail _ hstep ih =>
    cases hstep with
    | pop s q' w v n hn hr =>
      exact ContextFreeGrammar.Derives.trans_produces ih
        ⟨selectedRule ν typeOf name n s, selectedRule_mem_rules ν typeOf name n s, hr⟩

/-- The SELFIES chain grammar has exactly the budget-indexed nonterminals and the selected
productions above. Its productions and reachable forms contain at most one nonterminal;
each queued symbol selects a unique successor, and every finite queue has a unique stopped
execution. Atom types are nonempty and finite;
the chosen alphabet of atom spellings is also explicitly finite, with `typeOf` allowing
several spellings for one type. Start emission includes zero-budget atoms; continuation
emission excludes them (`selectedRule`). Directional single-bond spellings are preserved at
unchanged order (`BondPart.demote`).

Source: Alston Lo et al., *Recent advances in the self-referencing embedded strings
(SELFIES) library*, Digital Discovery 2 (2023), 897–908, §§3.2–3.3, equations (8)–(13),
[doi:10.1039/d3dd00044c](https://doi.org/10.1039/d3dd00044c). This is the later library
chain grammar, not the different supplementary production system of the 2020 paper. -/
public theorem selfies_chain_grammar_wanted {A P : Type} [Fintype A] [Nonempty A]
    [Fintype P] (ν : A → ℕ) (typeOf : P → A) (name : P → String) :
    let g := chainGrammar ν typeOf name
    (∀ a, ν a ≤ maxBudget ν) ∧
    (∃ a, maxBudget ν = ν a) ∧
    Fintype.card (Nonterminal (maxBudget ν)) = maxBudget ν + 1 ∧
    (∀ n s, (nonterminals (selectedRule ν typeOf name n s).output).length ≤ 1) ∧
    (∀ w, g.Generates w → (nonterminals w).length ≤ 1) ∧
    (∀ c c₁ c₂, QueueStep ν typeOf name c c₁ →
      QueueStep ν typeOf name c c₂ → c₁ = c₂) ∧
    (∀ q, ∃! c,
      Relation.ReflTransGen (QueueStep ν typeOf name)
        (q, [.nonterminal none]) c ∧ Stopped c) ∧
    (∀ q c, Relation.ReflTransGen (QueueStep ν typeOf name)
      (q, [.nonterminal none]) c → g.Generates c.2)
    := by
  refine ⟨fun a => Finset.le_sup (Finset.mem_univ a), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty ν
    exact ⟨a, ha⟩
  · change Fintype.card (Option (Fin (maxBudget ν))) = maxBudget ν + 1
    rw [Fintype.card_option, Fintype.card_fin]
  · exact selectedRule_output_length ν typeOf name
  · intro w hw
    induction hw with
    | refl => simp [nonterminals]
    | tail _ hprod ih =>
      obtain ⟨r, hrmem, hrw⟩ := hprod
      obtain ⟨p, q', hpq, hpq'⟩ := ContextFreeRule.Rewrites.exists_parts hrw
      obtain ⟨n, s, hns⟩ := mem_rules_selected ν typeOf name hrmem
      rw [hpq] at ih
      have hparts : nonterminals p = [] ∧ nonterminals q' = [] := by
        have hlen : (nonterminals p ++ [r.input] ++ nonterminals q').length ≤ 1 := by
          simpa [nonterminals_append, nonterminals] using ih
        exact parts_empty_of_length hlen
      rw [hpq']
      simp only [nonterminals_append, hparts.1, hparts.2, List.nil_append, List.append_nil]
      rw [← hns]
      exact selectedRule_output_length ν typeOf name n s
  · exact fun c c₁ c₂ h₁ h₂ => step_deterministic ν typeOf name h₁ h₂
  · intro q
    obtain ⟨c, hc, hsc⟩ := exists_stopped ν typeOf name q [.nonterminal none] none rfl
    refine ⟨c, ⟨hc, hsc⟩, ?_⟩
    intro c' hc'
    exact (stopped_unique ν typeOf name q [.nonterminal none] c c' hc hsc hc'.1 hc'.2).symm
  · exact generates_of_rtc ν typeOf name

end Domains.Chemistry.Cheminformatics.SelfiesChainGrammarWanted
