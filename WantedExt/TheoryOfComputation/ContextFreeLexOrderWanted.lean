/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Languages.ContextFree.Encoded
public import CSLibExt.Computability.Languages.ContextFree.PrefixGrammar
public import CSLibExt.Computability.Languages.LexOrder

set_option autoImplicit false

/-!
# Decision problems for lexicographic orders of context-free languages

Words over $\{0,1\}$ are lists of booleans, $0$ being `false` and $1$ being `true`, and $<_\ell$
is their lexicographic order (`Cslib.Language.lex_lt_iff`): $u <_\ell v$ if $u$ is a proper
prefix of $v$, or $u = x0y$ and $v = x1z$ for some words $x, y, z$. A context-free grammar over
$\{0,1\}$ is given to a machine as an encoded grammar (`Cslib.Language.EncodedCFG Bool`), and "no
algorithm decides" is stated with `Cslib.Decidability.TM2Decidable`. A promise problem, which
asks for correct answers only on the inputs satisfying a promise, is undecidable when no
predicate that a multi-stack Turing machine decides agrees with the property on all of those
inputs.

## Main statements

* `Cslib.Decidability.not_tm2Decidable_isLexDense`,
  `Cslib.Decidability.not_tm2Decidable_hasLexOrderTypeEta`: it is undecidable whether
  $(L(G), <_\ell)$ is dense, and whether its order type is $\eta$ (Theorem 3.3 of the source).
* `Cslib.Decidability.not_tm2Decidable_isLexDense_prefixGrammar`,
  `Cslib.Decidability.not_tm2Decidable_hasLexOrderTypeEta_prefixGrammar`: both stay undecidable
  as promise problems restricted to prefix grammars.
* `Cslib.Decidability.not_tm2Decidable_isPrefixGrammar`: whether a grammar is a prefix grammar
  is undecidable (Remark 2.1 of the source, credited to Boasson).
* `Cslib.Decidability.not_tm2Decidable_lexIsomorphic_rightLinear`,
  `Cslib.Decidability.not_tm2Decidable_lexIsomorphic_rightLinear_prefixGrammar`: for a
  context-free grammar $G$ and a right-linear grammar $G'$, it is undecidable whether
  $(L(G), <_\ell)$ and $(L(G'), <_\ell)$ are isomorphic, also on prefix grammars (Theorem 3.4 of
  the source).
* `Cslib.Decidability.not_tm2Decidable_lexIsomorphic`: it is undecidable whether the
  lexicographic orders of the languages of two context-free grammars have the same order type.
* `Cslib.Decidability.tm2Decidable_lexIsomorphic_rightLinear`: for right-linear grammars,
  isomorphism of the lexicographic orders is decidable (a result of Thomas that the source
  recalls).

## References

* Z. Ésik, "An undecidable property of context-free linear orders", *Information Processing
  Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
  ("An undecidable property of context-free languages"), <https://arxiv.org/abs/1004.1736v1>:
  Theorems 3.3 and 3.4, Remark 2.1 and the definitions of Section 2, in the numbering of that
  version.
-/

@[expose] public section

namespace Cslib.Decidability

open Cslib.Language

/-- **Density of context-free lexicographic orders is undecidable.** Let words over $\{0,1\}$
be lists of booleans, $0$ being `false` and $1$ being `true`, ordered lexicographically
($<_\ell$, with $0 < 1$). No multi-stack Turing machine decides, for a context-free grammar $G$
over $\{0,1\}$ given as an encoded grammar (`Cslib.Language.EncodedCFG Bool`), whether
$(L(G), <_\ell)$ is dense (`Cslib.Language.IsLexDense`): whether $L(G)$ has at least two words
and between any two words $u <_\ell v$ of $L(G)$ lies a third. That is, this predicate of
encoded grammars is not `Cslib.Decidability.TM2Decidable`.

Source: Z. Ésik, "An undecidable property of context-free linear orders", *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 ("An undecidable property of context-free languages"),
<https://arxiv.org/abs/1004.1736v1>: Theorem 3.3, in the numbering of that version. -/
public theorem_wanted not_tm2Decidable_isLexDense :
    ¬TM2Decidable fun g : EncodedCFG Bool ↦ IsLexDense g.language

/-- **Order type η of context-free lexicographic orders is undecidable.** Let words over
$\{0,1\}$ be lists of booleans, $0$ being `false` and $1$ being `true`, ordered
lexicographically ($<_\ell$, with $0 < 1$). No multi-stack Turing machine decides, for a
context-free grammar $G$ over $\{0,1\}$ given as an encoded grammar
(`Cslib.Language.EncodedCFG Bool`), whether the order type of $(L(G), <_\ell)$ is $\eta$, the
order type of the rationals (`Cslib.Language.HasLexOrderTypeEta`): whether $(L(G), <_\ell)$ is
isomorphic to $(\mathbb{Q}, <)$. That is, this predicate of encoded grammars is not
`Cslib.Decidability.TM2Decidable`.

Source: Z. Ésik, "An undecidable property of context-free linear orders", *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 ("An undecidable property of context-free languages"),
<https://arxiv.org/abs/1004.1736v1>: Theorem 3.3, in the numbering of that version. -/
public theorem_wanted not_tm2Decidable_hasLexOrderTypeEta :
    ¬TM2Decidable fun g : EncodedCFG Bool ↦ HasLexOrderTypeEta g.language

/-- **Density stays undecidable on prefix grammars.** Let words over $\{0,1\}$ be lists of
booleans, $0$ being `false` and $1$ being `true`, ordered lexicographically ($<_\ell$, with
$0 < 1$). No predicate $q$ of encoded grammars (`Cslib.Language.EncodedCFG Bool`) that a
multi-stack Turing machine decides (`Cslib.Decidability.TM2Decidable`) satisfies
$q(G) \iff (L(G), <_\ell)$ is dense (`Cslib.Language.IsLexDense`) for every encoded grammar $G$
over $\{0,1\}$ that is a prefix grammar (`Cslib.Language.IsPrefixGrammar`: the language
generated from each nonterminal of $G$ is prefix-free). The machine halts on every input; its
answers on grammars that are not prefix grammars are unconstrained.

Source: Z. Ésik, "An undecidable property of context-free linear orders", *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 ("An undecidable property of context-free languages"),
<https://arxiv.org/abs/1004.1736v1>: Theorem 3.3, stated there for context-free (prefix)
grammars, in the numbering of that version. -/
public theorem_wanted not_tm2Decidable_isLexDense_prefixGrammar :
    ¬∃ q : EncodedCFG Bool → Prop, TM2Decidable q ∧
      ∀ g : EncodedCFG Bool, IsPrefixGrammar g.toCFG → (q g ↔ IsLexDense g.language)

/-- **Order type η stays undecidable on prefix grammars.** Let words over $\{0,1\}$ be lists of
booleans, $0$ being `false` and $1$ being `true`, ordered lexicographically ($<_\ell$, with
$0 < 1$). No predicate $q$ of encoded grammars (`Cslib.Language.EncodedCFG Bool`) that a
multi-stack Turing machine decides (`Cslib.Decidability.TM2Decidable`) satisfies
$q(G) \iff$ the order type of $(L(G), <_\ell)$ is $\eta$, that is, $(L(G), <_\ell)$ is
isomorphic to $(\mathbb{Q}, <)$ (`Cslib.Language.HasLexOrderTypeEta`), for every encoded
grammar $G$ over $\{0,1\}$ that is a prefix grammar (`Cslib.Language.IsPrefixGrammar`: the
language generated from each nonterminal of $G$ is prefix-free). The machine halts on every
input; its answers on grammars that are not prefix grammars are unconstrained.

Source: Z. Ésik, "An undecidable property of context-free linear orders", *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 ("An undecidable property of context-free languages"),
<https://arxiv.org/abs/1004.1736v1>: Theorem 3.3, stated there for context-free (prefix)
grammars, in the numbering of that version. -/
public theorem_wanted not_tm2Decidable_hasLexOrderTypeEta_prefixGrammar :
    ¬∃ q : EncodedCFG Bool → Prop, TM2Decidable q ∧
      ∀ g : EncodedCFG Bool, IsPrefixGrammar g.toCFG → (q g ↔ HasLexOrderTypeEta g.language)

/-- **Being a prefix grammar is undecidable.** No multi-stack Turing machine decides, for a
context-free grammar $G$ over $\{0,1\}$ given as an encoded grammar
(`Cslib.Language.EncodedCFG Bool`), whether $G$ is a prefix grammar
(`Cslib.Language.IsPrefixGrammar`): whether, for every nonterminal $A$ of $G$, the language
generated from $A$ is prefix-free. The nonterminals of an encoded grammar are all the natural
numbers; one without productions generates the empty language, which is prefix-free. That is,
this predicate of encoded grammars is not `Cslib.Decidability.TM2Decidable`.

Source: Z. Ésik, "An undecidable property of context-free linear orders", *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 ("An undecidable property of context-free languages"),
<https://arxiv.org/abs/1004.1736v1>: Remark 2.1, in the numbering of that version. The source
credits the result to Boasson, names no alphabet and does not prove it. -/
public theorem_wanted not_tm2Decidable_isPrefixGrammar :
    ¬TM2Decidable fun g : EncodedCFG Bool ↦ IsPrefixGrammar g.toCFG

/-- **Isomorphism with a right-linear grammar's lexicographic order is undecidable.** Let words
over $\{0,1\}$ be lists of booleans, $0$ being `false` and $1$ being `true`, ordered
lexicographically ($<_\ell$, with $0 < 1$). No predicate $q$ of pairs of encoded grammars
(`Cslib.Language.EncodedCFG Bool`) that a multi-stack Turing machine decides
(`Cslib.Decidability.TM2Decidable`) satisfies
$q(G, G') \iff (L(G), <_\ell) \cong (L(G'), <_\ell)$ (`Cslib.Language.LexIsomorphic`) for every
pair of encoded grammars $G, G'$ over $\{0,1\}$ with $G'$ right-linear
(`Cslib.Language.IsRightLinear`: in the right-hand side of each production of $G'$, every symbol
except possibly the last one is a terminal). The machine halts on every input; its answers on
pairs whose second grammar is not right-linear are unconstrained.

Source: Z. Ésik, "An undecidable property of context-free linear orders", *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 ("An undecidable property of context-free languages"),
<https://arxiv.org/abs/1004.1736v1>: Theorem 3.4, in the numbering of that version. -/
public theorem_wanted not_tm2Decidable_lexIsomorphic_rightLinear :
    ¬∃ q : EncodedCFG Bool × EncodedCFG Bool → Prop, TM2Decidable q ∧
      ∀ g g' : EncodedCFG Bool, IsRightLinear g'.toCFG →
        (q (g, g') ↔ LexIsomorphic g.language g'.language)

/-- **Isomorphism with a right-linear grammar's lexicographic order is undecidable on prefix
grammars.** Let words over $\{0,1\}$ be lists of booleans, $0$ being `false` and $1$ being
`true`, ordered lexicographically ($<_\ell$, with $0 < 1$). No predicate $q$ of pairs of encoded
grammars (`Cslib.Language.EncodedCFG Bool`) that a multi-stack Turing machine decides
(`Cslib.Decidability.TM2Decidable`) satisfies
$q(G, G') \iff (L(G), <_\ell) \cong (L(G'), <_\ell)$ (`Cslib.Language.LexIsomorphic`) for every
pair of encoded grammars $G, G'$ over $\{0,1\}$ such that $G$ is a prefix grammar and $G'$ is a
right-linear prefix grammar (`Cslib.Language.IsPrefixGrammar`: the language generated from each
nonterminal is prefix-free; `Cslib.Language.IsRightLinear`: in the right-hand side of each
production, every symbol except possibly the last one is a terminal). The machine halts on every
input; its answers on other pairs are unconstrained.

Source: Z. Ésik, "An undecidable property of context-free linear orders", *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 ("An undecidable property of context-free languages"),
<https://arxiv.org/abs/1004.1736v1>: Theorem 3.4, stated there for a context-free (prefix)
grammar and a right linear (prefix) grammar, in the numbering of that version. -/
public theorem_wanted not_tm2Decidable_lexIsomorphic_rightLinear_prefixGrammar :
    ¬∃ q : EncodedCFG Bool × EncodedCFG Bool → Prop, TM2Decidable q ∧
      ∀ g g' : EncodedCFG Bool, IsPrefixGrammar g.toCFG → IsRightLinear g'.toCFG →
        IsPrefixGrammar g'.toCFG → (q (g, g') ↔ LexIsomorphic g.language g'.language)

/-- **Equality of order types of context-free lexicographic orders is undecidable.** Let words
over $\{0,1\}$ be lists of booleans, $0$ being `false` and $1$ being `true`, ordered
lexicographically ($<_\ell$, with $0 < 1$). No multi-stack Turing machine decides, for two
context-free grammars $G$ and $G'$ over $\{0,1\}$ given as a pair of encoded grammars
(`Cslib.Language.EncodedCFG Bool`), whether $(L(G), <_\ell)$ and $(L(G'), <_\ell)$ are
isomorphic, that is, have the same order type (`Cslib.Language.LexIsomorphic`). That is, this
predicate of pairs of encoded grammars is not `Cslib.Decidability.TM2Decidable`.

Source: Z. Ésik, "An undecidable property of context-free linear orders", *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 ("An undecidable property of context-free languages"),
<https://arxiv.org/abs/1004.1736v1>: derived there from Theorem 3.4, in the numbering of that
version. -/
public theorem_wanted not_tm2Decidable_lexIsomorphic :
    ¬TM2Decidable fun p : EncodedCFG Bool × EncodedCFG Bool ↦
      LexIsomorphic p.1.language p.2.language

/-- **Isomorphism of regular lexicographic orders is decidable.** Let words over $\{0,1\}$ be
lists of booleans, $0$ being `false` and $1$ being `true`, ordered lexicographically
($<_\ell$, with $0 < 1$). Some predicate $q$ of pairs of encoded grammars
(`Cslib.Language.EncodedCFG Bool`) is decided by a multi-stack Turing machine
(`Cslib.Decidability.TM2Decidable`) and satisfies
$q(G, G') \iff (L(G), <_\ell) \cong (L(G'), <_\ell)$ (`Cslib.Language.LexIsomorphic`) for every
pair of right-linear encoded grammars $G, G'$ over $\{0,1\}$ (`Cslib.Language.IsRightLinear`:
in the right-hand side of each production, every symbol except possibly the last one is a
terminal); its answers on other pairs are unconstrained. Regular languages are given here by
right-linear grammars.

Source: Z. Ésik, "An undecidable property of context-free linear orders", *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 ("An undecidable property of context-free languages"),
<https://arxiv.org/abs/1004.1736v1>. The source recalls this result of Thomas and does not
prove it. -/
public theorem_wanted tm2Decidable_lexIsomorphic_rightLinear :
    ∃ q : EncodedCFG Bool × EncodedCFG Bool → Prop, TM2Decidable q ∧
      ∀ g g' : EncodedCFG Bool, IsRightLinear g.toCFG → IsRightLinear g'.toCFG →
        (q (g, g') ↔ LexIsomorphic g.language g'.language)

end Cslib.Decidability
