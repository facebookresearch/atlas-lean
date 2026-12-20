# Existential real arithmetic with additional functions

Fix a vocabulary $\tau$ of function symbols with specified real interpretations. A term is built from real variables, $0$, $1$, addition, multiplication and the functions in $\tau$. Sentences are closed formulas built from atoms $s<t$ and $s=t$ using conjunction, disjunction and existential quantification over the reals. If a term is undefined, an atom containing it is false.

The class $\exists\mathbb R_\tau$ consists of the decision problems polynomial-time many-one reducible to deciding whether such a sentence is true. The strict variant $\exists\mathbb R^{<}_\tau$ uses only atoms $s<t$, with the same connectives and quantifiers; it does not allow negation. A single function in the subscript denotes the corresponding singleton vocabulary.

## Depends on

- [Polynomial-time many-one reducibility](../../../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/polytime-many-one.md)

## Proof depends on

None.

## Sources

- T. Hankala, M. Hannula, J. Kontinen and J. Virtema, [Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions](https://ojs.aaai.org/index.php/AAAI/article/download/29118/30114), AAAI 2024, p. 12279, “Preliminaries,” especially (1).
