# EUCLIDEAN p-CENTER is NP-complete

The decision problem [EUCLIDEAN p-CENTER](euclidean-pcenter-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EUCLIDEAN p-CENTER belongs to NP](euclidean-pcenter-mem-np.md), and [SAT reduces to EUCLIDEAN p-CENTER](sat-dec-poly-many-one-red-euclidean-pcen.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Euclidean PCenter Dec](euclidean-pcenter-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EUCLIDEAN p-CENTER belongs to NP](euclidean-pcenter-mem-np.md)
- [SAT reduces to EUCLIDEAN p-CENTER](sat-dec-poly-many-one-red-euclidean-pcen.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Megiddo and Supowit (1984); Crescenzi and Kann, MINIMUM GEOMETRIC DISK COVER.
