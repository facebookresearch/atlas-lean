# RECOGNITION OF CPG GRAPHS is NP-complete

The decision problem [RECOGNITION OF CPG GRAPHS](cpg-recognition-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECOGNITION OF CPG GRAPHS belongs to NP](cpg-recognition-mem-np.md), and [SAT reduces to RECOGNITION OF CPG GRAPHS](sat-dec-poly-many-one-red-cpg-recognitio.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Cpg Recognition Dec](cpg-recognition-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECOGNITION OF CPG GRAPHS belongs to NP](cpg-recognition-mem-np.md)
- [SAT reduces to RECOGNITION OF CPG GRAPHS](sat-dec-poly-many-one-red-cpg-recognitio.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Champseix, Galby, Munaro and Ries (2021), Theorems 4 and 10.
