/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Cheminformatics.ValenceMolecularGraph
public import Mathlib.Computability.ContextFreeGrammar

/-!
# The SELFIES chain-derivation grammar

Atom symbols select productions; they are not the terminal words parsed by the grammar.
The finite type `P` indexes the chosen atom spellings, `typeOf : P → A` names their atom
types, and `name : P → String` gives their atom parts. This explicitly fixes a finite
atom-symbol alphabet, independently of the finite atom-type universe: finiteness of `A`
alone would not make an unrestricted collection of spellings finite.

Terminals are SMILES characters. `none` is the start nonterminal; `some j` is `X_(j+1)`.
There is no `X_0` nonterminal. Queue exhaustion reads a sentential form by erasure, whereas
Mathlib's grammar language requires a fully terminal derivation.

This is the chain layer of the later library grammar. Branch and ring symbols, argument
consumption, recursion, restoration of a parent site, and deferred ring-budget updates
are outside its alphabet and transition relation. Budgets have the meaning used by
`MolecularGraph.IsAdmissible`; no assertion about chemical stability or SMILES syntactic
validity is made here.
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

/-- Delete nonterminals to read the SMILES output of a sentential form. -/
def erase {N : Type} (w : List (Symbol Char N)) : List Char :=
  w.filterMap (fun x => match x with
    | .terminal c => some c
    | .nonterminal _ => none)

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

/-- All queue outputs, including erasure of a continuation left by queue exhaustion. -/
def outputLanguage {A P : Type} [Fintype A] (ν : A → ℕ) (typeOf : P → A)
    (name : P → String) : Language Char :=
  {w | ∃ q c,
    Relation.ReflTransGen (QueueStep ν typeOf name)
      (q, [.nonterminal none]) c ∧ Stopped c ∧ erase c.2 = w}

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
theorem_wanted selfies_chain_grammar_wanted {A P : Type} [Fintype A] [Nonempty A]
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

end Domains.Chemistry.Cheminformatics.SelfiesChainGrammarWanted
