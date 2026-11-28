# COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX is NP-complete

The decision problem [COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX](collapse-to-one-complex-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX belongs to NP](collapse-to-one-complex-mem-np.md), and [SAT reduces to COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX](sat-dec-poly-many-one-red-collapse-to-on.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Collapse To One Complex Dec](collapse-to-one-complex-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX belongs to NP](collapse-to-one-complex-mem-np.md)
- [SAT reduces to COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX](sat-dec-poly-many-one-red-collapse-to-on.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Malgouyres and Francés (2008); Tancer (2016).
