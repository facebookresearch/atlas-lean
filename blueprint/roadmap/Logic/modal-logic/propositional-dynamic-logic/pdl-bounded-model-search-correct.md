# Correctness and termination of bounded PDL model search

For each PDL formula $\varphi$ over natural-number names, both bounded model searches
terminate. $\operatorname{satSearch}(\varphi)$ returns `true` exactly when some world of
some standard PDL model satisfies $\varphi$. $\operatorname{validSearch}(\varphi)$ returns
`true` exactly when every world of every standard PDL model satisfies $\varphi$.

The closure calculation and the evaluator recurse on proper subexpressions (including
formulas in tests). The outer search ranges over an explicitly bounded number of finite
bit assignments. On $n$ worlds an iteration edge is witnessed by a path of length at most
$n-1$, by deleting cycles, with the empty path allowed. Thus the matrices and vectors compute
the standard semantics. The small model property bounds the search: relabel a witnessing
finite model by consecutive integers and keep just the symbols occurring in the input.
Induction on formulas and programs shows that the discarded symbols cannot affect the result.
For validity, searching for a model of the negation searches for a counterexample.

## Depends on

- [Bounded model search for PDL](pdl-bounded-model-search.md)
- [PDL model](propositional-dynamic-logic-pdl/model.md)
- [Satisfaction of PDL formulas](propositional-dynamic-logic-pdl/sat.md)

## Proof depends on

- [Small model property for PDL](pdl-small-model-property.md)
- [Relation denoted by a PDL program](propositional-dynamic-logic-pdl/prog-rel.md)

## Sources

- D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, §5.4, pp. 171–172 (satisfiability and validity); §6.2, Theorem 6.5 and its decidability corollary, pp. 198–199; §8.1, p. 211 (bounded enumeration and finite-model checking).
- A. Platzer, [*Theory of Dynamic Logic*](https://www.cs.cmu.edu/~fp/courses/15816-s10/lectures/25-DLtheo.pdf), 15-816 Lecture 25, April 27, 2010, Theorem 4, p. L25.4.
