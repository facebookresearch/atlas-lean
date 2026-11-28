# FARTHEST STRING is NP-complete

The decision problem [FARTHEST STRING](farthest-string-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FARTHEST STRING belongs to NP](farthest-string-mem-np.md), and [SAT reduces to FARTHEST STRING](sat-dec-poly-many-one-red-farthest-strin.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Farthest String Dec](farthest-string-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FARTHEST STRING belongs to NP](farthest-string-mem-np.md)
- [SAT reduces to FARTHEST STRING](sat-dec-poly-many-one-red-farthest-strin.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Lanctot, Li, Ma, Wang, and Zhang (2003).
