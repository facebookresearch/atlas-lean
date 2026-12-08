# MINIMUM EQUIVALENT DIGRAPH is NP-complete

The decision problem MINIMUM EQUIVALENT
DIGRAPH belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction
to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM EQUIVALENT DIGRAPH belongs to NP](minimum-equivalent-digraph-mem-np.md), and [SAT reduces to MINIMUM EQUIVALENT DIGRAPH](sat-dec-poly-many-one-red-minimum-equiva.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MINIMUM EQUIVALENT DIGRAPH as a decision problem](minimum-equivalent-digraph-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM EQUIVALENT DIGRAPH belongs to NP](minimum-equivalent-digraph-mem-np.md)
- [SAT reduces to MINIMUM EQUIVALENT DIGRAPH](sat-dec-poly-many-one-red-minimum-equiva.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), MINIMUM EQUIVALENT DIGRAPH; Alfred V. Aho, Michael R. Garey, and Jeffrey D. Ullman, "The transitive reduction of a directed graph", SIAM Journal on Computing 1 (1972), 131-137 (distinguishing transitive reduction from the minimum equivalent subgraph and the hardness connection); Dennis M. Moyles and Gerald L. Thompson, "An algorithm for finding a minimum equivalent graph of a digraph", Journal of the ACM 16 (1969), 455-460.
