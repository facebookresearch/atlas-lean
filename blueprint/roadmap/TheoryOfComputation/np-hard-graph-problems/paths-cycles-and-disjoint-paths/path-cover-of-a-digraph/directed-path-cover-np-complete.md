# DIRECTED PATH COVER is NP-complete

The decision problem DIRECTED PATH COVER is in NP,
and every decision problem in NP has a polynomial-time many-one reduction to
DIRECTED PATH COVER.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIRECTED PATH COVER belongs to NP](directed-path-cover-mem-np.md), and [SAT reduces to DIRECTED PATH COVER](sat-dec-poly-many-one-red-directed-path.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DIRECTED PATH COVER as a decision problem](directed-path-cover-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIRECTED PATH COVER belongs to NP](directed-path-cover-mem-np.md)
- [SAT reduces to DIRECTED PATH COVER](sat-dec-poly-many-one-red-directed-path.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), PATH COVER (the case $K = 1$ is HAMILTONIAN PATH).
