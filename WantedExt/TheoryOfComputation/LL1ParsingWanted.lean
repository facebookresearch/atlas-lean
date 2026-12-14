/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.ContextFree.Yields

/-!
# Semantic LL(1) predictive parsing is correct on LL(1) grammars

The statement is registered here as a `theorem_wanted`. The `FIRST`
and `FOLLOW` sets are defined through derivations
(`Cslib.Language.Yields` and `ContextFreeGrammar.Derives`), and the
LL(1) condition is the standard disjointness condition.

Nothing here is an executable parser. `ll1SemanticChoose` is a
*semantic abstraction*: it picks a production by classical choice
(`Classical.propDecidable` / `Classical.choose`) over a `FIRST`/`FOLLOW`
condition stated with the semantic derivability predicates
`Yields` / `Derives`. Evaluating it presupposes decisions about
derivability, so it does not compute a parse table. An executable
predictive parser would instead compute `FIRST` and `FOLLOW` by a
least-fixpoint iteration over the finite grammar (which needs
decidable equality on terminals and nonterminals and a termination
argument for the fixpoint), then build the table from those computed
sets; that construction is not attempted here. What
`ll1SemanticParse_correct` records is the specification an
executable parser must satisfy: the semantic choice, applied
deterministically at each nonterminal, accepts exactly the words of
an LL(1) grammar. Correctness needs the LL(1) disjointness at every
prediction step and a fuel bound for completeness, so it is left as
a `theorem_wanted`. The Earley recognizer, whose correctness
`Cslib.Language.earleyAccepts_iff` is proved in `CSLibExt`, covers
general context-free grammars.
-/

@[expose] public section

namespace Cslib.LL1ParsingWanted

open Cslib.Language

variable {T : Type*}

-- The derivability oracle: this instance is what lets the `if` in
-- `ll1SemanticChoose` decide an existential over the semantic
-- `FIRST`/`FOLLOW` predicates. It is the reason the definitions below
-- are a semantic abstraction, not an executable parser.
attribute [local instance] Classical.propDecidable

/-- **FIRST sets of sentential forms.**
Let $g$ be a context-free grammar with terminal alphabet $T$, nonterminals $N$ and start symbol $S$;
a sentential form is a word $\alpha$ over $T \cup N$, and $\alpha \Rightarrow^* w$ means that
$\alpha$ derives the terminal word $w \in T^*$.

The FIRST set of a sentential form $\alpha$ is the set of terminals that can begin a terminal word
derived from $\alpha$:

$$\mathrm{FIRST}(\alpha) = \{\, a \in T : \alpha \Rightarrow^* a u \text{ for some } u \in T^*
\,\}.$$

It is defined through derivations, not as the result of a fixpoint computation.

Source: A. V. Aho, M. S. Lam, R. Sethi, and J. D. Ullman, *Compilers: Principles, Techniques, and
Tools*, 2nd ed., Chapter 4.

Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (predictive parsing). -/
public def firstSet (g : ContextFreeGrammar T) (α : List (Symbol T g.NT)) :
    Set T :=
  {a | ∃ u, Yields g α (a :: u)}

/-- **Nullable sentential forms.**
Let $g$ be a context-free grammar with terminal alphabet $T$, nonterminals $N$ and start symbol $S$;
a sentential form is a word $\alpha$ over $T \cup N$, and $\alpha \Rightarrow^* w$ means that
$\alpha$ derives the terminal word $w \in T^*$.

A sentential form $\alpha$ is nullable when it derives the empty word: $\alpha \Rightarrow^*
\varepsilon$.

Source: A. V. Aho, M. S. Lam, R. Sethi, and J. D. Ullman, *Compilers: Principles, Techniques, and
Tools*, 2nd ed., Chapter 4.

Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (predictive parsing). -/
public def nullableForm (g : ContextFreeGrammar T) (α : List (Symbol T g.NT)) :
    Prop :=
  Yields g α []

/-- **FOLLOW sets of nonterminals.**
Let $g$ be a context-free grammar with terminal alphabet $T$, nonterminals $N$ and start symbol $S$;
a sentential form is a word $\alpha$ over $T \cup N$, and $\alpha \Rightarrow^* w$ means that
$\alpha$ derives the terminal word $w \in T^*$. Write $\Rightarrow^*$ also for derivation of
sentential forms.

The FOLLOW set of a nonterminal $A$ is the set of terminals that occur immediately after $A$ in some
sentential form derived from the start symbol:

$$\mathrm{FOLLOW}(A) = \{\, a \in T : S \Rightarrow^* u\, A\, a\, v \text{ for some sentential forms
} u, v \,\}.$$

It is defined through derivations, not as the result of a fixpoint computation. The end of input is
not a member.

Source: A. V. Aho, M. S. Lam, R. Sethi, and J. D. Ullman, *Compilers: Principles, Techniques, and
Tools*, 2nd ed., Chapter 4.

Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (predictive parsing). -/
public def followSet (g : ContextFreeGrammar T) (A : g.NT) : Set T :=
  {a | ∃ (u v : List (Symbol T g.NT)), g.Derives
    [Symbol.nonterminal g.initial]
    (u ++ [Symbol.nonterminal A, Symbol.terminal a] ++ v)}

/-- **LL(1) grammars.**
Let $g$ be a context-free grammar with terminal alphabet $T$, nonterminals $N$ and start symbol $S$;
a sentential form is a word $\alpha$ over $T \cup N$, and $\alpha \Rightarrow^* w$ means that
$\alpha$ derives the terminal word $w \in T^*$. FIRST, FOLLOW and nullability are as defined through
derivations.

The grammar $g$ is LL(1) when for every nonterminal $A$ and every two distinct productions $A \to
\alpha$ and $A \to \beta$ of $g$:

1. $\mathrm{FIRST}(\alpha) \cap \mathrm{FIRST}(\beta) = \emptyset$;
2. if $\alpha$ is nullable, then $\mathrm{FIRST}(\beta) \cap \mathrm{FOLLOW}(A) = \emptyset$, and if
$\beta$ is nullable, then $\mathrm{FIRST}(\alpha) \cap \mathrm{FOLLOW}(A) = \emptyset$;
3. $\alpha$ and $\beta$ are not both nullable.

Source: A. V. Aho, M. S. Lam, R. Sethi, and J. D. Ullman, *Compilers: Principles, Techniques, and
Tools*, 2nd ed., Chapter 4.

Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (predictive parsing);
Hopcroft, Motwani, and Ullman, Introduction to Automata Theory,
Languages, and Computation, 3rd ed., Chapter 5. -/
public def IsLL1 (g : ContextFreeGrammar T) : Prop :=
  ∀ {A : g.NT} {r₁ r₂ : ContextFreeRule T g.NT},
    r₁ ∈ g.rules → r₂ ∈ g.rules → r₁.input = A → r₂.input = A →
      r₁ ≠ r₂ →
        (firstSet g r₁.output ∩ firstSet g r₂.output) = ∅ ∧
          (nullableForm g r₁.output →
            (firstSet g r₂.output ∩ followSet g A) = ∅) ∧
          (nullableForm g r₂.output →
            (firstSet g r₁.output ∩ followSet g A) = ∅) ∧
          ¬ (nullableForm g r₁.output ∧ nullableForm g r₂.output)

/-- **The LL(1) table entry.**
Let $g$ be a context-free grammar with terminal alphabet $T$, nonterminals $N$ and start symbol $S$;
a sentential form is a word $\alpha$ over $T \cup N$, and $\alpha \Rightarrow^* w$ means that
$\alpha$ derives the terminal word $w \in T^*$. FIRST, FOLLOW and nullability are as defined through
derivations.

For a nonterminal $A$ and a lookahead that is either a terminal $b$ or the end of input, the LL(1)
table entry $M[A, \cdot]$ is defined as follows. Call a production $A \to \alpha$ of $g$ admissible

- for the lookahead $b$, if $b \in \mathrm{FIRST}(\alpha)$, or $\alpha$ is nullable and $b \in
\mathrm{FOLLOW}(A)$;
- for the end of input, if $\alpha$ is nullable.

If some production of $A$ is admissible, the entry is one admissible production, chosen arbitrarily;
otherwise the entry is empty. The entry is a mathematical choice, not the output of a
table-construction algorithm.

Source: A. V. Aho, M. S. Lam, R. Sethi, and J. D. Ullman, *Compilers: Principles, Techniques, and
Tools*, 2nd ed., Chapter 4.

Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (predictive parsing). -/
public noncomputable def ll1SemanticChoose (g : ContextFreeGrammar T)
    (A : g.NT) (a : Option T) : Option (ContextFreeRule T g.NT) :=
  if h : ∃ r ∈ g.rules, r.input = A ∧
      (match a with
       | some b => b ∈ firstSet g r.output ∨
           (nullableForm g r.output ∧ b ∈ followSet g A)
       | none => nullableForm g r.output) then
    some (Classical.choose h)
  else none

/-- **The LL(1) predictive parser.**
Let $g$ be a context-free grammar with terminal alphabet $T$, nonterminals $N$ and start symbol $S$;
a sentential form is a word $\alpha$ over $T \cup N$, and $\alpha \Rightarrow^* w$ means that
$\alpha$ derives the terminal word $w \in T^*$. The terminal alphabet $T$ has decidable equality,
which the parser uses to match a terminal on the stack against the next input letter. The table
entry for a nonterminal $A$ and a lookahead $b$ (a letter, or the end of input) is some production
$A \to \alpha$ of $g$ with $b \in \mathrm{FIRST}(\alpha)$, or with $\alpha \Rightarrow^*
\varepsilon$ and $b \in \mathrm{FOLLOW}(A)$ (for the end of input: with $\alpha \Rightarrow^*
\varepsilon$), chosen by classical choice when one exists, and empty otherwise. Because FIRST,
FOLLOW and nullability are stated through derivability, and the entry is picked by choice, the
definition below is a semantic recurrence, not an executable parser.

The predictive parser $\mathrm{parse}(k, \gamma, w) \in \{\mathrm{true}, \mathrm{false}\}$, for a
step budget $k \in \mathbb{N}$, a stack $\gamma$ (a sentential form, top first) and a remaining
input $w \in T^*$, is defined by recursion on $k$:

- $\mathrm{parse}(0, \gamma, w) = \mathrm{false}$;
- $\mathrm{parse}(k+1, \varepsilon, \varepsilon) = \mathrm{true}$ and $\mathrm{parse}(k+1,
\varepsilon, b w) = \mathrm{false}$;
- $\mathrm{parse}(k+1, a \gamma, \varepsilon) = \mathrm{false}$ for a terminal $a$;
- $\mathrm{parse}(k+1, a \gamma, b w) = \mathrm{parse}(k, \gamma, w)$ if $a = b$, and
$\mathrm{false}$ otherwise;
- $\mathrm{parse}(k+1, A \gamma, w) = \mathrm{parse}(k, \alpha \gamma, w)$ if the table entry for
$A$ and the first letter of $w$ (the end of input if $w = \varepsilon$) is the production $A \to
\alpha$, and $\mathrm{false}$ if that entry is empty.

So the parser accepts exactly when the stack and the input become empty together within the step
budget.

Source: A. V. Aho, M. S. Lam, R. Sethi, and J. D. Ullman, *Compilers: Principles, Techniques, and
Tools*, 2nd ed., Chapter 4.

Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (predictive parsing). -/
public noncomputable def ll1SemanticParse [DecidableEq T]
    (g : ContextFreeGrammar T) :
    ℕ → List (Symbol T g.NT) → List T → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | _ + 1, [], _ :: _ => false
  | _ + 1, Symbol.terminal _ :: _, [] => false
  | fuel + 1, Symbol.terminal a :: stack, b :: input =>
      if a = b then ll1SemanticParse g fuel stack input else false
  | fuel + 1, Symbol.nonterminal A :: stack, input =>
      match ll1SemanticChoose g A input.head? with
      | some r => ll1SemanticParse g fuel (r.output ++ stack) input
      | none => false

/-- Semantic LL(1) predictive parsing is correct on LL(1) grammars:
the semantic parser accepts a word for some fuel bound exactly
when the word is in the grammar's language. The fuel existential
is outside the equivalence: putting it inside would make the
statement vacuous for words outside the language, since
`ll1SemanticParse g 0 … = false` always. This is a statement
about the semantic abstraction, not about an executable parser.
Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (predictive parsing);
Hopcroft, Motwani, and Ullman, Introduction to Automata Theory,
Languages, and Computation, 3rd ed., Chapter 5. -/
public theorem_wanted ll1SemanticParse_correct {T : Type*} [DecidableEq T]
    {g : ContextFreeGrammar T} (hg : IsLL1 g) (w : List T) :
    (∃ (fuel : ℕ),
      ll1SemanticParse g fuel [Symbol.nonterminal g.initial] w = true) ↔
        w ∈ g.language

end Cslib.LL1ParsingWanted
