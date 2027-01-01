# No polynomial-time algorithm computes width-k generalized hypertree decompositions unless P = NP

Fix an integer $k \ge 2$. Assuming $\mathrm{P} \ne \mathrm{NP}$, there is no polynomial-time algorithm that, given an
input conjunctive query $q$, outputs a
[generalized hypertree decomposition](../generalized-hypertree-decompositions/generalized-hypertree-decomposition.md) of $q$ of width at most $k$
whenever $q \in \mathrm{GHW}(k)$.

## Remarks

In contrast, for $k = 1$,
[$\mathrm{GHW}(1)$ is the class of acyclic conjunctive queries](generalized-hypertreewidth-one-is-acyclicity.md), and a
join tree (equivalently a generalized hypertree decomposition of width at most $1$) is
[computable in linear time](join-processing-proof-ingredients/join-trees-of-acyclic-cqs-in-linear-time.md).

## Depends on

- [Generalized Hypertree Decomposition](../generalized-hypertree-decompositions/generalized-hypertree-decomposition.md)
- [Width](../generalized-hypertree-decompositions/width.md)
- [Hypergraph](../generalized-hypertree-decompositions/hypergraph.md)
- [GHW](../generalized-hypertree-decompositions/ghw.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Deciding generalized hypertreewidth at most k is NP-complete](deciding-generalized-hypertreewidth-at-most-k-is-np-complete.md)
- [An NP-complete problem in P gives P = NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/consequences-of-canonical-polynomial-time-reduct/p-eq-np.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Theorem 22.9 and its proof (pp. 188–189), and Proposition 18.8 (p. 157) for $k = 1$.
- G. Gottlob, M. Lanzinger, R. Pichler and I. Razgon, "Complexity Analysis of Generalized and Fractional Hypertree Decompositions", *Journal of the ACM* 68(5), Article 38 (2021), pp. 38:1–38:50, <https://doi.org/10.1145/3457374>, Section 1 (pp. 38:2 and 38:4, intractability of $\mathrm{Check}(\mathrm{GHD}, k)$).
