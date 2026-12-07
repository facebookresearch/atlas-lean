# CORRELATION CLUSTERING is NP-complete

The CORRELATION CLUSTERING decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CORRELATION CLUSTERING belongs to NP](correlation-clustering-mem-np.md), and [SAT reduces to CORRELATION CLUSTERING](sat-dec-poly-many-one-red-correlation-cl.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CORRELATION CLUSTERING as a decision problem](correlation-clustering-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CORRELATION CLUSTERING belongs to NP](correlation-clustering-mem-np.md)
- [SAT reduces to CORRELATION CLUSTERING](sat-dec-poly-many-one-red-correlation-cl.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. Bansal, A. Blum and S. Chawla, "Correlation clustering", Machine Learning 56 (2004), 89-113, doi:10.1023/B:MACH.0000033116.57574.95, Section 3 (decision version of minimizing disagreements; reduction from PARTITION INTO TRIANGLES).
