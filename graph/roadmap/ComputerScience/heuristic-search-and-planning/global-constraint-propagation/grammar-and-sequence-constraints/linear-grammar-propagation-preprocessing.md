# Quadratic GRAMMAR propagation for general linear grammars: proof obligation

The target is the bound of Theorem 3 of Katsirelos, Maneth, Narodytska and Walsh: enforce generalized arc consistency of GRAMMAR in $O(n^2|G|)$ table operations for $n\ge 1$ distinct variables with finite terminal domains $D_1,\ldots,D_n$ and a linear context-free grammar $G$ without empty productions. A terminal-domain membership test and a table lookup each take constant time; scanning explicit domains for input or output costs an additional $O(\sum_{i=1}^n |D_i|)$. Here each right-hand side has at most one nonterminal, and $|G|$ counts the symbols on both sides of all productions. In particular the input may have a production $A\to B$ between two nonterminals.

The proof proceeds through rules $A\to aB$, $A\to Ba$ and $A\to a$, where $a$ is a terminal. The preprocessing obligation is to account for all permitted input rules within the stated bound, measured in the size of the **original** grammar, while preserving the supported assignments. An expansion needs a source-backed treatment of rules consuming no terminal, as well as of long right-hand sides, and a bound on the work performed before and during propagation. The [normal-form case](normalized-linear-grammar-gac.md) starts with the three displayed rule forms already given.

## Depends on

- [Linear grammars](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/grammars-and-regular-expressions/is-linear.md): at most one nonterminal per right-hand side.
- [GRAMMAR and REGULAR constraints](grammar-constraint.md): assignments and their words.
- [Generalized arc consistency](../generalized-arc-consistency.md): the supported values to preserve.
- [Symbol size](symbol-size.md): the input-size parameter of the bound.

## Proof depends on

- [Quadratic GRAMMAR propagation in linear normal form](normalized-linear-grammar-gac.md): the propagation bound after the preprocessing step in the cited proof.

## Sources

- G. Katsirelos, S. Maneth, N. Narodytska and T. Walsh, [“Restricted global grammar constraints”](https://doi.org/10.1007/978-3-642-04244-7_40), CP 2009, pp. 501–508, §§2 and 4, Theorem 3 and the opening of its proof ([arXiv:0906.5233v1](https://arxiv.org/abs/0906.5233v1)). For the normal form the authors cite K. Wagner and G. Wechsung, *Computational Complexity* (1986), Theorem 12.3.
