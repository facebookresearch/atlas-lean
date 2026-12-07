# QUADRATIC ASSIGNMENT is NP-complete

The decision problem QUADRATIC ASSIGNMENT lies in NP,
and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [QUADRATIC ASSIGNMENT belongs to NP](quadratic-assignment-mem-np.md), and [SAT reduces to QUADRATIC ASSIGNMENT](sat-dec-poly-many-one-red-quadratic-assi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [QUADRATIC ASSIGNMENT as a decision problem](quadratic-assignment-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [QUADRATIC ASSIGNMENT belongs to NP](quadratic-assignment-mem-np.md)
- [SAT reduces to QUADRATIC ASSIGNMENT](sat-dec-poly-many-one-red-quadratic-assi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), QUADRATIC ASSIGNMENT PROBLEM; Sartaj Sahni and Teofilo F. Gonzalez, "P-complete approximation problems" (1976).
