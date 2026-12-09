# The stratified expression grammar is unambiguous

This page concerns the stratified grammar for arithmetic expressions built from numerals with sums, products and parentheses. It asks whether a word can be parsed in more than one way from a nonterminal of that grammar.

Consider the stratified expression grammar over numerals $n$:

$$
E \to E + T \mid T, \qquad T \to T * F \mid F, \qquad F \to (E) \mid n.
$$

Here $E$, $T$ and $F$ are the nonterminals, and $n$ stands for any numeral. A word is a string of numerals and the symbols $+$, $*$, $($ and $)$. For a nonterminal $X$, an $X$-word is a word that has a parse tree from $X$.

**Theorem.** The grammar is unambiguous: every word has at most one parse tree from each nonterminal.

**Proof.** By strong induction on the length of the word. Call an occurrence of $+$ or $*$ *top-level* if it lies outside all parentheses.
- An $E$-parse uses $E \to E + T$ exactly when the word has a top-level $+$, and then it must split at the last such $+$, because a $T$-word has no top-level $+$.
- Likewise a $T$-parse splits at the last top-level $*$, because an $F$-word has none.
- An $F$-word is a numeral or a parenthesized $E$-word.

So each step of the parse is forced, and the induction hypothesis applies to the shorter parts.

## Background

- [Ambiguous grammars](../../../TheoryOfComputation/context-free-languages/grammars-and-pushdown-automata/ambiguity-of-context-free-grammars/is-ambiguous.md)

## Sources

- J. Prins, *Operator Precedence and Stratified Grammars*, Lecture 7 of COMP 520: Compilers, University of North Carolina, 2022, <https://www.cs.unc.edu/~prins/Classes/520/LECS/07-Precedence.pdf>: slides 3–5 (the ambiguous expression grammar and the stratified grammar $E ::= E + T \mid T$, $T ::= T * F \mid F$, $F ::= (E) \mid num$). The proof above is written out here.
- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979.
