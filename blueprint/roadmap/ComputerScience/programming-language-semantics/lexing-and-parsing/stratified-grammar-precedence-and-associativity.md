# Stratified grammar: precedence and associativity

This page concerns how the stratified expression grammar groups sums and products when its parse trees are turned into abstract syntax trees. It asks which operator binds tighter and in which direction each operator associates.

Consider the stratified expression grammar over numerals $n$:

$$
E \to E + T \mid T, \qquad T \to T * F \mid F, \qquad F \to (E) \mid n.
$$

Here $E$, $T$ and $F$ are the nonterminals, and $n$ stands for any numeral. A word is a string of numerals and the symbols $+$, $*$, $($ and $)$. For a nonterminal $X$, an $X$-word is a word that has a parse tree from $X$.

Abstract syntax trees are numerals, sums $a \oplus b$ and products $a \otimes b$, where $a$ and $b$ are abstract syntax trees. A parse tree maps to an abstract syntax tree by sending $E \to E + T$ to $\oplus$, $T \to T * F$ to $\otimes$, and $F \to (E)$ to the tree of $E$, and by passing through the unit productions.

**Theorem.** Under this map, $*$ binds tighter than $+$, and both operators associate to the left. For example, $2 + 3 * 4$ maps to $2 \oplus (3 \otimes 4)$, and $2 + 3 + 4$ maps to $(2 \oplus 3) \oplus 4$.

**Proof.** Call an occurrence of $+$ or $*$ *top-level* if it lies outside all parentheses. As shown in the proof of [The stratified expression grammar is unambiguous](the-stratified-expression-grammar-is-unambiguous.md), an $E$-parse splits at the last top-level $+$, and a $T$-parse splits at the last top-level $*$. Splitting at the last top-level operator makes the left operand absorb all earlier operators of the same level, which gives left associativity. A top-level $+$ is always split before any $*$, which gives the precedence of $*$.

## Sources

- J. Prins, *Operator Precedence and Stratified Grammars*, Lecture 7 of COMP 520: Compilers, University of North Carolina, 2022, <https://www.cs.unc.edu/~prins/Classes/520/LECS/07-Precedence.pdf>: slides 3–5 (how the stratified grammar $E ::= E + T \mid T$, $T ::= T * F \mid F$, $F ::= (E) \mid num$ encodes associativity and precedence). The proof above is written out here.
