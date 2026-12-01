# DOMATIC NUMBER of circular-arc graphs is NP-complete

The decision problem [DOMATIC NUMBER of circular-arc graphs](domatic-number-circular-arc-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMATIC NUMBER of circular-arc graphs belongs to NP](domatic-number-circular-arc-mem-np.md), and [SAT reduces to DOMATIC NUMBER of circular-arc graphs](sat-dec-poly-many-one-red-domatic-number.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Domatic Number Circular Arc Dec](domatic-number-circular-arc-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMATIC NUMBER of circular-arc graphs belongs to NP](domatic-number-circular-arc-mem-np.md)
- [SAT reduces to DOMATIC NUMBER of circular-arc graphs](sat-dec-poly-many-one-red-domatic-number.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [GT3]; Bonuccelli (1985); Sprague (1999).
