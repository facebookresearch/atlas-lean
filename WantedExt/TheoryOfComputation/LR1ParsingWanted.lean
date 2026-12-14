/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.ContextFree.Deterministic

/-!
# LR(1) grammars generate deterministic context-free languages

The statement is registered here as a `theorem_wanted`. The LR(1)
condition `IsLR1` is stated as three conditions on the reduce and
shift actions of the grammar, read off rightmost derivations and
indexed by viable prefix and one-letter lookahead: for every viable
prefix `π` and lookahead `ℓ`, at most one reduce handle applies, and
a reduce handle and a shift on `ℓ` never both apply; the third
concerns the augmented grammar, which adds a fresh start symbol `S'`
with the production `S' → S`. At `[S]` with end of input the
augmented grammar accepts; no reduction by an original production may
compete with that action. A reduce action counts only when a
rightmost derivation reaches its handle with a terminal word after
it. When every nonterminal reachable from `S` derives a terminal
word, this condition agrees with conflict-freedom of the canonical
LR(1) table of the augmented grammar. That correspondence is not
proved here. Without that restriction the canonical table can have a
conflict that no rightmost derivation reaches: for `S → a | A a U`
with `A → ε` and no production for `U`, its initial state both shifts
`a` and reduces by `A → ε` on lookahead `a`, yet `IsLR1` holds, since
`A a U` derives no terminal word, so `A` is never rewritten in a
rightmost derivation. Comparing only
two reductions with the same viable prefix would miss shift/reduce
conflicts: the even-palindrome grammar `S → 0 S 0 | 1 S 1 | ε` has a
shift/reduce conflict at viable prefix `[0]` with lookahead `0`
(reduce `S → ε` versus shift `0`), yet every pair of reductions
sharing a viable prefix agrees, so a reductions-only condition would
wrongly classify it as LR(1) even though its language is not
deterministic context-free. Without the last clause, the ambiguous
grammar `S → S | a` would pass: at end of input its viable prefixes
`[S]` and `[a]` have one handle each. Building the canonical LR(1) parser
(items with lookahead, closure, goto, action/goto tables) and showing
it is a deterministic pushdown automaton is a large construction, so
the theorem is left as a `theorem_wanted`. The parser accepts by
final state; it is turned into end-marker acceptance by draining the
stack on the end marker exactly from accepting LR states. The
converse, that every deterministic context-free language has an LR(1)
grammar, is Knuth's theorem; see the audit row.
-/

@[expose] public section

namespace Cslib.LR1ParsingWanted

open Cslib.Language

variable {T : Type*}

/-- **Rightmost derivation steps.**
Let $g$ be a context-free grammar with terminal alphabet $T$, nonterminals $N$ and start symbol $S$;
sentential forms are words over $T \cup N$.

A sentential form $u$ rewrites to $v$ in one rightmost step, $u \Rightarrow_{\mathrm{rm}} v$, when
there are a production $A \to \beta$ of $g$ and sentential forms $p, q$ with

$$u = p\, A\, q, \qquad v = p\, \beta\, q,$$

and every symbol of $q$ is a terminal. So the rewritten nonterminal is the rightmost nonterminal of
$u$.

Source: A. V. Aho, M. S. Lam, R. Sethi, and J. D. Ullman, *Compilers: Principles, Techniques, and
Tools*, 2nd ed., Chapter 4.

Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (LR parsing); Knuth, "On
the translation of languages from left to right", Information and
Control 8 (1965), 607-639. -/
public def RightmostStep (g : ContextFreeGrammar T)
    (u v : List (Symbol T g.NT)) : Prop :=
  ∃ (r : ContextFreeRule T g.NT) (p q : List (Symbol T g.NT)),
    r ∈ g.rules ∧ u = p ++ Symbol.nonterminal r.input :: q ∧
      v = p ++ r.output ++ q ∧ ∀ s ∈ q, ∃ a, s = Symbol.terminal a

/-- **Rightmost derivations.**
Let $g$ be a context-free grammar with terminal alphabet $T$, nonterminals $N$ and start symbol $S$;
sentential forms are words over $T \cup N$.

Rightmost derivability $u \Rightarrow_{\mathrm{rm}}^* v$ is the reflexive-transitive closure of the
rightmost step relation: $u \Rightarrow_{\mathrm{rm}} v$ holds when $u = p A q$ and $v = p \beta q$
for a production $A \to \beta$ of $g$ and a word $q$ of terminals. Thus $u
\Rightarrow_{\mathrm{rm}}^* v$ when $v$ arises from $u$ by finitely many (possibly zero) rightmost
steps.

Source: A. V. Aho, M. S. Lam, R. Sethi, and J. D. Ullman, *Compilers: Principles, Techniques, and
Tools*, 2nd ed., Chapter 4.

Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (LR parsing); Knuth, "On
the translation of languages from left to right", Information and
Control 8 (1965), 607-639. -/
public def RightmostDerives (g : ContextFreeGrammar T)
    (u v : List (Symbol T g.NT)) : Prop :=
  Relation.ReflTransGen (RightmostStep g) u v

/-- **One-letter lookahead of a word.**
For a word $w$ over an alphabet $T$, the one-letter lookahead $\mathrm{first}_1(w)$ is the first
letter of $w$ if $w \ne \varepsilon$, and the end-of-input marker if $w = \varepsilon$:

$$\mathrm{first}_1(a w') = a, \qquad \mathrm{first}_1(\varepsilon) = \text{end of input}.$$

Source: A. V. Aho, M. S. Lam, R. Sethi, and J. D. Ullman, *Compilers: Principles, Techniques, and
Tools*, 2nd ed., Chapter 4.

Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (LR parsing); Knuth, "On
the translation of languages from left to right", Information and
Control 8 (1965), 607-639. -/
public def first1 (w : List T) : Option T :=
  w.head?

/-- **Viable prefixes.**
Let $g$ be a context-free grammar with terminal alphabet $T$, nonterminals $N$ and start symbol $S$;
sentential forms are words over $T \cup N$. Here $\Rightarrow_{\mathrm{rm}}^*$ denotes rightmost
derivation (the reflexive-transitive closure of rightmost steps, each rewriting the rightmost
nonterminal).

A sentential form $\pi$ is a viable prefix of $g$ when there are a sentential form $\alpha$, a
nonterminal $A$, a production $A \to \beta$ of $g$ and a terminal word $w$ with $S
\Rightarrow_{\mathrm{rm}}^* \alpha A w$ such that $\pi$ is a prefix of $\alpha\beta$ (that is,
$\alpha\beta = \pi\rho$ for some $\rho$).

Source: A. V. Aho, M. S. Lam, R. Sethi, and J. D. Ullman, *Compilers: Principles, Techniques, and
Tools*, 2nd ed., Chapter 4.

Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (LR parsing); Knuth, "On
the translation of languages from left to right", Information and
Control 8 (1965), 607-639. -/
public def IsViablePrefix (g : ContextFreeGrammar T)
    (π : List (Symbol T g.NT)) : Prop :=
  ∃ (α : List (Symbol T g.NT)) (A : g.NT) (β : List (Symbol T g.NT))
    (w : List T),
    RightmostDerives g [Symbol.nonterminal g.initial]
        (α ++ [Symbol.nonterminal A] ++ w.map Symbol.terminal) ∧
      (∃ r ∈ g.rules, r.input = A ∧ r.output = β ∧ π <+: α ++ β)

/-- **Reduce actions of an LR(1) parser.**
Let $g$ be a context-free grammar with terminal alphabet $T$, nonterminals $N$ and start symbol $S$;
sentential forms are words over $T \cup N$. Here $\Rightarrow_{\mathrm{rm}}^*$ denotes rightmost
derivation (the reflexive-transitive closure of rightmost steps, each rewriting the rightmost
nonterminal). Let $\pi$ be a sentential form and $\ell$ a lookahead (a terminal or the end of
input).

A reduce action at $\pi$ with lookahead $\ell$ by the handle $(\alpha, A, \beta)$ with right context
$w \in T^*$ means: $\pi = \alpha\beta$, $S \Rightarrow_{\mathrm{rm}}^* \alpha A w$, $A \to \beta$ is
a production of $g$, and $\ell$ is the first letter of $w$ ($\ell$ is the end of input if $w =
\varepsilon$).

Source: A. V. Aho, M. S. Lam, R. Sethi, and J. D. Ullman, *Compilers: Principles, Techniques, and
Tools*, 2nd ed., Chapter 4.

Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (LR parsing); Knuth, "On
the translation of languages from left to right", Information and
Control 8 (1965), 607-639. -/
public def IsReduceAction (g : ContextFreeGrammar T)
    (π : List (Symbol T g.NT)) (ℓ : Option T)
    (α : List (Symbol T g.NT)) (A : g.NT) (β : List (Symbol T g.NT))
    (w : List T) : Prop :=
  π = α ++ β ∧
    RightmostDerives g [Symbol.nonterminal g.initial]
        (α ++ [Symbol.nonterminal A] ++ w.map Symbol.terminal) ∧
      (∃ r ∈ g.rules, r.input = A ∧ r.output = β) ∧ first1 w = ℓ

/-- **Shift actions of an LR(1) parser.**
Let $g$ be a context-free grammar with terminal alphabet $T$, nonterminals $N$ and start symbol $S$;
sentential forms are words over $T \cup N$. Here $\Rightarrow_{\mathrm{rm}}^*$ denotes rightmost
derivation (the reflexive-transitive closure of rightmost steps, each rewriting the rightmost
nonterminal). A sentential form $\pi$ is a viable prefix of $g$ when there are a sentential form
$\alpha$, a nonterminal $A$, a production $A \to \beta$ of $g$ and a terminal word $w$ with $S
\Rightarrow_{\mathrm{rm}}^* \alpha A w$ such that $\pi$ is a prefix of $\alpha\beta$ (that is,
$\alpha\beta = \pi\rho$ for some $\rho$).

For a sentential form $\pi$ and a lookahead $\ell$, there is a shift action at $\pi$ with lookahead
$\ell$ when $\ell$ is a terminal $a$ (not the end of input) and $\pi a$ is a viable prefix.

Source: A. V. Aho, M. S. Lam, R. Sethi, and J. D. Ullman, *Compilers: Principles, Techniques, and
Tools*, 2nd ed., Chapter 4.

Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (LR parsing); Knuth, "On
the translation of languages from left to right", Information and
Control 8 (1965), 607-639. -/
public def IsShiftAction (g : ContextFreeGrammar T)
    (π : List (Symbol T g.NT)) (ℓ : Option T) : Prop :=
  ∃ (a : T), ℓ = some a ∧
    IsViablePrefix g (π ++ [Symbol.terminal a])

/-- `IsLR1 g` holds when three conditions on the reduce and shift
actions of `g` hold, with the actions read off rightmost derivations
(`IsReduceAction`, `IsShiftAction`). For every viable prefix `π` and
lookahead `ℓ`, any two reduce actions with that prefix and lookahead
have the same handle (the same left context, nonterminal, and
production output), and no reduce action coexists with a shift
action on `ℓ`. The third condition concerns the augmented grammar,
which adds a fresh start symbol `S'` and the production `S' → S`,
where `S` is `g.initial`; its reduce action at viable prefix `[S]`
with lookahead `none` is the accept action, and it adds no other
shift or reduce action. At `[S]` with end of input the augmented
grammar accepts; no reduction by an original production
(`IsReduceAction g`) may compete with that action. The first clause
rules out reduce/reduce conflicts, the second shift/reduce conflicts,
and the third conflicts with the accept action; without it, the
ambiguous grammar `S → S | a` would count as LR(1). A reduce action
counts only when a rightmost derivation reaches its handle with a
terminal word after it. When every nonterminal reachable from `S`
derives a terminal word, this condition agrees with conflict-freedom
of the canonical LR(1) table of the augmented grammar. That
correspondence is not proved here. Without that restriction the two
can differ: `S → a | A a U` with `A → ε` and no production for `U`
satisfies `IsLR1`, although the canonical initial state both shifts
`a` and reduces by `A → ε` on lookahead `a`.
Source: Aho, Lam, Sethi, and Ullman, Compilers: Principles,
Techniques, and Tools, 2nd ed., Chapter 4 (LR parsing); Knuth, "On
the translation of languages from left to right", Information and
Control 8 (1965), 607-639. -/
public def IsLR1 (g : ContextFreeGrammar T) : Prop :=
  (∀ {π : List (Symbol T g.NT)} {ℓ : Option T}
    {α₁ α₂ : List (Symbol T g.NT)} {A₁ A₂ : g.NT}
    {β₁ β₂ : List (Symbol T g.NT)} {w₁ w₂ : List T},
    IsReduceAction g π ℓ α₁ A₁ β₁ w₁ →
    IsReduceAction g π ℓ α₂ A₂ β₂ w₂ →
      α₁ = α₂ ∧ A₁ = A₂ ∧ β₁ = β₂) ∧
  (∀ {π : List (Symbol T g.NT)} {ℓ : Option T}
    {α : List (Symbol T g.NT)} {A : g.NT}
    {β : List (Symbol T g.NT)} {w : List T},
    IsReduceAction g π ℓ α A β w → ¬ IsShiftAction g π ℓ) ∧
  (∀ {α : List (Symbol T g.NT)} {A : g.NT}
    {β : List (Symbol T g.NT)} {w : List T},
    ¬ IsReduceAction g [Symbol.nonterminal g.initial] none α A β w)

/-- The language of an LR(1) grammar is deterministic context-free.
Source: Knuth, "On the translation of languages from left to
right", Information and Control 8 (1965), 607-639; Aho, Lam, Sethi,
and Ullman, Compilers: Principles, Techniques, and Tools, 2nd ed.,
Chapter 4 (LR parsing). -/
public theorem_wanted isDeterministicContextFree_of_isLR1 {T : Type*}
    {g : ContextFreeGrammar T} (hg : IsLR1 g) :
    IsDeterministicContextFree g.language

end Cslib.LR1ParsingWanted
