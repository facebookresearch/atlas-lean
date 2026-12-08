# GRAPH k-COLORABILITY is NP-complete

For every natural number $k \ge 4$, the decision problem GRAPH $k$-COLORABILITY belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH K-COLORABILITY belongs to NP for every fixed `K ≥ 4`](fixed-kcolorability-mem-np.md), and [3-COLOR reduces to GRAPH K-COLORABILITY for every fixed `K ≥ 4`](../part-01/col3-dec-poly-many-one-red-fixed-kcolora.md), a reduction in the direction from 3-COLOR to this problem. Since 3-COLOR is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH k-COLORABILITY as a decision problem](fixed-kcolorability-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH K-COLORABILITY belongs to NP for every fixed `K ≥ 4`](fixed-kcolorability-mem-np.md)
- [3-COLOR reduces to GRAPH K-COLORABILITY for every fixed `K ≥ 4`](../part-01/col3-dec-poly-many-one-red-fixed-kcolora.md)
- [3-COLOR is NP-complete](../../graph-3-coloring/part-09/col3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC NUMBER), comment "remains NP-complete for all fixed K ≥ 3".
- M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems", Theoretical Computer Science 1 (1976), 237-267, doi:10.1016/0304-3975(76)90059-1.
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations*, Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9.
