# Complexity of separation-logic abduction

For quantifier-free symbolic heaps with points-to predicates and acyclic list segments, deciding whether a consistent abductive solution $M$ exists for $\Delta \ast M \models H$ is NP-complete, whereas extending the assertion language with full propositional connectives and separating implication renders validity and abduction undecidable.

Formally, given two symbolic heaps $\Delta$ and $H$ in the quantifier-free fragment $\mathrm{SH}(\mapsto, \mathrm{ls})$, the *consistent abduction decision problem* asks whether there exists a symbolic heap $M$ such that:

1. $\Delta \ast M$ is satisfiable (excluding the trivial solution $M = \bot$);
2. $\Delta \ast M \models H$ holds over all concrete stores and finite partial heaps.

Under this formulation:

- for points-to and list-segment symbolic heaps (as well as array-segment symbolic heaps with linear arithmetic bounds), consistent abduction is NP-complete (and remains NP-complete when restricted to non-trivial consistent solutions);
- in full propositional separation logic with separating implication ($-\mkern-6mu\ast$) over finite heaps with at least two fields or arbitrary value domains, validity and hence abduction are undecidable.

The NP upper bound follows from a polynomial-size witness bound on missing spatial atoms and pure equalities/disequalities, while NP-hardness reduces from Boolean satisfiability via disjointness and aliasing constraints.

## Depends on

- [Bi-abduction](../symbolic-heaps-and-bi-abduction/bi-abduction.md)
- [Symbolic heaps with list segments](../symbolic-heaps-and-bi-abduction/symbolic-heaps-with-list-segments.md)

## Proof depends on

- [Bi-abduction](../symbolic-heaps-and-bi-abduction/bi-abduction.md)
- [Symbolic heaps with list segments](../symbolic-heaps-and-bi-abduction/symbolic-heaps-with-list-segments.md)

## Sources

- J. Brotherston, N. Gorogiannis and M. Kanovich, "Biabduction (and Related Problems) in Array Separation Logic", *Proceedings of CADE-26*, LNCS 10395, Springer, 2017, pp. 472–490, [DOI 10.1007/978-3-319-63046-5_29](https://doi.org/10.1007/978-3-319-63046-5_29), Theorems 4.2 and 5.4.
- J. Brotherston and M. Kanovich, "Undecidability of Propositional Separation Logic and Its Neighbours", *Journal of the ACM* 61(2), 2014, Article 14, [DOI 10.1145/2542667](https://doi.org/10.1145/2542667), Theorem 3.1.
