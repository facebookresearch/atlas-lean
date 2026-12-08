# AKARI (LIGHT UP) is NP-complete

The Akari decision problem belongs to NP, and every
decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [AKARI (LIGHT UP) belongs to NP](akari-mem-np.md), and [SAT reduces to AKARI (LIGHT UP)](sat-dec-poly-many-one-red-akari.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The Akari decision problem](akari-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [AKARI (LIGHT UP) belongs to NP](akari-mem-np.md)
- [SAT reduces to AKARI (LIGHT UP)](sat-dec-poly-many-one-red-akari.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Brandon McPhail, "Light Up is NP-complete", unpublished manuscript, 2005.
