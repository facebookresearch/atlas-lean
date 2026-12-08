# EDGE COLORING is NP-complete

The EDGE COLORING decision problem belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EDGE COLORING belongs to NP](edge-coloring-mem-np.md), and [SAT reduces to EDGE COLORING](sat-dec-poly-many-one-red-edge-coloring.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EDGE COLORING as a decision problem](edge-coloring-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EDGE COLORING belongs to NP](edge-coloring-mem-np.md)
- [SAT reduces to EDGE COLORING](sat-dec-poly-many-one-red-edge-coloring.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), EDGE COLORING; Ian Holyer, "The NP-completeness of edge-coloring" (1981).
