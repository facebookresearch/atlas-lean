# DEGREE-CONSTRAINED SPANNING TREE is NP-complete

The decision problem
DEGREE-CONSTRAINED SPANNING TREE belongs to the class NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DEGREE-CONSTRAINED SPANNING TREE belongs to NP](degree-constrained-spanning-tree-mem-np.md), and [SAT reduces to DEGREE-CONSTRAINED SPANNING TREE](sat-dec-poly-many-one-red-degree-constra-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DEGREE-CONSTRAINED SPANNING TREE as a decision problem](degree-constrained-spanning-tree-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DEGREE-CONSTRAINED SPANNING TREE belongs to NP](degree-constrained-spanning-tree-mem-np.md)
- [SAT reduces to DEGREE-CONSTRAINED SPANNING TREE](sat-dec-poly-many-one-red-degree-constra-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), DEGREE-CONSTRAINED SPANNING TREE (the case $K = 2$ is HAMILTONIAN PATH).
