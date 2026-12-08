# k-COLORABILITY OF TRIANGLE-FREE GRAPHS is NP-complete for every fixed k ≥ 3

For every natural number $k \ge 3$, the decision problem $k$-COLORABILITY OF TRIANGLE-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [K-COLORABILITY OF TRIANGLE-FREE GRAPHS belongs to NP for every fixed `K ≥ 3`](triangle-free-kcolorability-mem-np.md), and [SAT reduces to K-COLORABILITY OF TRIANGLE-FREE GRAPHS for every fixed `K ≥ 3`](sat-dec-poly-many-one-red-triangle-free.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [k-COLORABILITY OF TRIANGLE-FREE GRAPHS as a decision problem](triangle-free-kcolorability-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [K-COLORABILITY OF TRIANGLE-FREE GRAPHS belongs to NP for every fixed `K ≥ 3`](triangle-free-kcolorability-mem-np.md)
- [SAT reduces to K-COLORABILITY OF TRIANGLE-FREE GRAPHS for every fixed `K ≥ 3`](sat-dec-poly-many-one-red-triangle-free.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
- F. Maffray and M. Preissmann, "On the NP-completeness of the k-colorability problem for triangle-free graphs", Discrete Mathematics 162 (1996), 313-317, doi:10.1016/S0012-365X(97)89267-9.
- M. Kamiński and V. V. Lozin, "Coloring edges and vertices of graphs without short or long cycles", Contributions to Discrete Mathematics 2 (2007), 61-66, doi:10.55016/ojs/cdm.v2i1.61890, Theorem 2.3.
