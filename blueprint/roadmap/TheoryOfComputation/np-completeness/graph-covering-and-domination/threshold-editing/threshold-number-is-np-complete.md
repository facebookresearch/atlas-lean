# THRESHOLD NUMBER is NP-complete

The decision problem [THRESHOLD NUMBER](threshold-number-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [THRESHOLD NUMBER belongs to NP](threshold-number-mem-np.md), and [SAT reduces to THRESHOLD NUMBER](sat-dec-poly-many-one-red-threshold-numb.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Threshold Number Dec](threshold-number-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [THRESHOLD NUMBER belongs to NP](threshold-number-mem-np.md)
- [SAT reduces to THRESHOLD NUMBER](sat-dec-poly-many-one-red-threshold-numb.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [GT63]; Chvátal and Hammer (1977); Yannakakis (1982).
