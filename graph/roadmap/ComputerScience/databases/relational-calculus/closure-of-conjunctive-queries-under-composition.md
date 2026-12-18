# Closure of conjunctive queries under composition

Over a database schema $\mathbf{R}$ with countably infinite domain $\mathbf{dom}$, if a conjunctive query program $P$ (with or without equality atoms) defines a final intensional relation $S$, then there exists a single rule-based conjunctive query $q$ with equality over $\mathbf{R}$ such that $q(I) = [P(I)](S)$ for every finite instance $I$ over $\mathbf{R}$.

Moreover, if the query defined by $P$ is satisfiable, then $q$ can be chosen without equality atoms.

## Depends on

- [Positive relational algebras: SPC, SPJR, SPCU and SPJRU](positive-relational-algebras-spc-spjr-spcu-spjru.md)
- [Rule-based conjunctive queries with equality, unions of conjunctive queries and nonrecursive Datalog](rule-based-cqs-with-equality-and-nonrecursive-datalog.md)

## Proof depends on

- [Elimination of equality in satisfiable conjunctive queries](elimination-of-equality-in-satisfiable-conjunctive-queries.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Section 4.3 Theorem 4.3.3 (p. 50) and Exercise 4.7 (p. 65).
