# SEPARATION is NP-complete

The decision problem SEPARATION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEPARATION belongs to NP](separation-mem-np.md), and [SAT reduces to SEPARATION](sat-dec-poly-many-one-red-separation.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEPARATION as a decision problem](separation-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEPARATION belongs to NP](separation-mem-np.md)
- [SAT reduces to SEPARATION](sat-dec-poly-many-one-red-separation.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Y.-T. Leung, O. Vornberger and J. D. Witthoff, "On some variants of the bandwidth minimization problem", SIAM Journal on Computing 13 (1984), 650-667, doi:10.1137/0213040 (abstract: "the separation problem which asks if there is a linear layout such that every pair of adjacent vertexes have a distance greater than k ... the separation and cycle-separation problems are both NP-complete for each fixed k ≥ 1").
- Z. Miller and D. Pritikin, "On the separation number of a graph", Networks 19 (1989), 651-666, doi:10.1002/net.3230190604 (restates the result: the problem "given a graph G and an integer k, is the quantity defined above greater than k?" is NP-complete, even for the case k = 1, by a simple reduction from the Hamiltonian path problem).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT40] BANDWIDTH (the dual problem).
