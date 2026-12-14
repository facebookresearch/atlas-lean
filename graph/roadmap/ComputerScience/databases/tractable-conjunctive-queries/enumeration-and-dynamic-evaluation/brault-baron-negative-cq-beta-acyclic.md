# Brault-Baron: a negative conjunctive query is easy if and only if it is beta-acyclic

A self-join-free negative conjunctive query, in which every atom is negated, is decidable in quasi-linear time exactly when its hypergraph is beta-acyclic, assuming triangles cannot be detected in near-quadratic time; beta-acyclic signed conjunctive queries are always quasi-linear.

**Theorem (Brault-Baron, 2012).** A *signed conjunctive query* is a sentence $\varphi = \exists \bar x\, (\ell_1 \wedge \dots \wedge \ell_m)$ in which each $\ell_i$ is an atom $R_i(\bar x_i)$ or a negated atom $\neg R_i(\bar x_i)$; it is *negative* if every $\ell_i$ is negated. Assume, as in the paper, that the relation symbols $R_1, \dots, R_m$ are pairwise distinct (no self-joins), that no variable is repeated inside an atom, and that every atom has positive arity; quantifiers range over the domain of the input structure. The hypergraph $H(\varphi)$ has the variables as vertices and the sets $\bar x_i$ as edges. A hypergraph is *$\beta$-acyclic* if every hypergraph obtained from it by deleting some of its edges is $\alpha$-acyclic. The input is a finite structure $\mathfrak S$, of size $n$ the sum of its domain size and of the total size of its relations, and $\varphi$ is *decidable in quasi-linear time* if some RAM algorithm decides $\mathfrak S \models \varphi$ in time $O(n \log^{c} n)$ for a constant $c$.

1. If $H(\varphi)$ is $\beta$-acyclic, then the signed conjunctive query $\varphi$ is decidable in quasi-linear time.
2. Assume that, for every constant $c$, triangle-freeness of a graph with $n$ vertices given by its adjacency matrix cannot be decided in time $O(n^2 \log^{c} n)$. Then a negative conjunctive query satisfying the assumptions above is decidable in quasi-linear time if and only if its hypergraph is $\beta$-acyclic.

## Expansion

The self-join-free assumption makes every atom matter: since each relation is an independent part of the input, no negated atom is redundant, so the hypergraph of the query is the right invariant. The easiness proof revisits the polynomial algorithm of Ordyniak, Paulusma and Szeider for satisfiability of $\beta$-acyclic CNF formulas: deciding a negative conjunctive query amounts to finding an assignment avoiding all tuples of the relations, and eliminating the variables along a $\beta$-elimination order (repeatedly removing a vertex whose edges form a chain under inclusion), with relations stored as sorted interval structures, takes quasi-linear time; positive atoms are handled by the same elimination. For the hardness direction, a hypergraph that is not $\beta$-acyclic has a sub-hypergraph that is not $\alpha$-acyclic and hence contains a cycle pattern, and a graph whose triangle-freeness is to be tested is encoded into the complements of relations placed along that pattern; these relations have size $O(n^2)$, so a quasi-linear algorithm would detect triangles in time $O(n^2 \log^{c} n)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Alpha- and beta-acyclic hypergraphs and beta-elimination orders.
- The variable-elimination algorithm for beta-acyclic CNF and its quasi-linear implementation over relations.
- The encoding of triangle detection into a negative query along a non-alpha-acyclic sub-hypergraph.

## Depends on

- [Characterizations of acyclic database schemas](../../join-processing/characterizations-of-acyclic-database-schemas.md)

## Proof depends on

- [Characterizations of acyclic database schemas](../../join-processing/characterizations-of-acyclic-database-schemas.md)

## Sources

- J. Brault-Baron, "A negative conjunctive query is easy if and only if it is beta-acyclic", Computer Science Logic 2012 (CSL 2012), LIPIcs 16, Schloss Dagstuhl, pp. 137–151, [doi:10.4230/LIPIcs.CSL.2012.137](https://doi.org/10.4230/LIPIcs.CSL.2012.137) (Theorem 10 (dichotomy) and Theorem 11 (easiness)).
