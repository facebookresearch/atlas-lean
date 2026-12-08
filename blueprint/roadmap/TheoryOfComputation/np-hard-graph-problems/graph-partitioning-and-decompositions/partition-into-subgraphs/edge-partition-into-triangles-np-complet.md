# EDGE PARTITION INTO TRIANGLES is NP-complete

The decision problem EDGE PARTITION INTO TRIANGLES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EDGE PARTITION INTO TRIANGLES belongs to NP](edge-partition-into-triangles-mem-np.md), and [SAT reduces to EDGE PARTITION INTO TRIANGLES](sat-dec-poly-many-one-red-edge-partition-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EDGE PARTITION INTO TRIANGLES as a decision problem](edge-partition-into-triangles-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EDGE PARTITION INTO TRIANGLES belongs to NP](edge-partition-into-triangles-mem-np.md)
- [SAT reduces to EDGE PARTITION INTO TRIANGLES](sat-dec-poly-many-one-red-edge-partition-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- I. Holyer, "The NP-completeness of some edge-partition problems", SIAM Journal on Computing 10(4) (1981), 713-717, doi:10.1137/0210054 (for each fixed `n ≥ 3` it is NP-complete to determine whether an arbitrary graph can be edge-partitioned into subgraphs isomorphic to the complete graph `K_n`; here `n = 3`).
