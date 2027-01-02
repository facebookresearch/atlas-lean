# Complexity of deciding whether a rewriting using views exists

Let $Q$ be a safe conjunctive query and $\mathcal V$ a finite set of safe conjunctive views over the densely totally ordered domain $(\mathbb{Q}, <)$, where built-in comparison atoms are drawn from $\{=, \ne, <, \le\}$ with rational constants encoded in binary (as for [conjunctive queries with arithmetic comparisons](../conjunctive-queries/conjunctive-queries-with-arithmetic-comparisons.md)), and [rewritings](rewritings-of-conjunctive-queries-using-views.md) are conjunctive queries over the database relation names, the view names and built-in comparison atoms containing at least one view atom.

1. If $Q$ may contain built-in comparison atoms and the views in $\mathcal V$ contain none, deciding whether a rewriting of $Q$ using $\mathcal V$ exists is NP-complete: it lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.
2. If both $Q$ and the views in $\mathcal V$ may contain built-in comparison atoms, deciding whether a rewriting of $Q$ using $\mathcal V$ exists is $\Pi_2^p$-complete: it lies in $\Pi_2^p$, and every decision problem in $\Pi_2^p$ has a polynomial-time many-one reduction to it.

## Depends on

- [Rewritings of conjunctive queries using views](rewritings-of-conjunctive-queries-using-views.md)
- [Conjunctive queries with arithmetic comparisons](../conjunctive-queries/conjunctive-queries-with-arithmetic-comparisons.md)
- [NP-complete decision problems](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)
- [The universal levels of the polynomial hierarchy](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pi-k.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [A query has a rewriting using a view exactly when its Boolean projection is contained in the view's](existence-of-a-rewriting-using-a-view.md)
- [Complexity of containment of conjunctive queries with arithmetic comparisons](../conjunctive-queries/complexity-of-containment-of-cqs-with-arithmetic-comparisons.md)

## Sources

- A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, "Answering queries using views", *Proceedings of the 14th ACM Symposium on Principles of Database Systems (PODS)*, 1995, pp. 95-104, <https://doi.org/10.1145/212433.220198> (authors' copy at <https://ftp.cs.toronto.edu/db/papers/pods95LMSS.ps.Z>), Section 2 (p. 96), Section 2.2 (p. 97) and Section 3, Propositions 3.1 and 3.2 (p. 97).
