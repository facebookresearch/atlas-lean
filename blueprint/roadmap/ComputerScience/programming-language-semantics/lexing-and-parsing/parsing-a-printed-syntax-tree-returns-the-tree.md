# Parsing a printed syntax tree returns the tree

This page concerns printing abstract syntax trees of sums and products as words with as few parentheses as possible. It asks whether parsing such a printed word with the stratified expression grammar recovers the tree that was printed.

Consider the stratified expression grammar over numerals $n$:

$$
E \to E + T \mid T, \qquad T \to T * F \mid F, \qquad F \to (E) \mid n.
$$

Here $E$, $T$ and $F$ are the nonterminals, and $n$ stands for any numeral. A word is a string of numerals and the symbols $+$, $*$, $($ and $)$. For a nonterminal $X$, an $X$-word is a word that has a parse tree from $X$.

Abstract syntax trees are numerals, sums $a \oplus b$ and products $a \otimes b$, where $a$ and $b$ are abstract syntax trees. A parse tree maps to an abstract syntax tree by sending $E \to E + T$ to $\oplus$, $T \to T * F$ to $\otimes$, and $F \to (E)$ to the tree of $E$, and by passing through the unit productions.

A tree is printed by writing a numeral as itself, a sum $a \oplus b$ as the print of $a$, then $+$, then the print of $b$, and a product $a \otimes b$ likewise with $*$. Printing with minimal parentheses means:
- parenthesize a sum when it is an operand of a product or the right operand of a sum;
- parenthesize a product when it is the right operand of a product.

**Theorem.** Print an abstract syntax tree with minimal parentheses as above. Parsing the printed word with $E$ returns the original tree.

**Proof.** By induction on the tree. The printed operands of a sum are an $E$-word on the left and a $T$-word on the right, since a right operand that is a sum is parenthesized. The printed operands of a product are a $T$-word and an $F$-word. By [The stratified expression grammar is unambiguous](the-stratified-expression-grammar-is-unambiguous.md) the unique parse reproduces the tree.

## Sources

- J. Prins, *Operator Precedence and Stratified Grammars*, Lecture 7 of COMP 520: Compilers, University of North Carolina, 2022, <https://www.cs.unc.edu/~prins/Classes/520/LECS/07-Precedence.pdf>: slide 8 (building abstract syntax trees bottom up). The proof above is written out here.
