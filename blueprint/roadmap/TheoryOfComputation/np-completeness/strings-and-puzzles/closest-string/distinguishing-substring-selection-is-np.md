# DISTINGUISHING SUBSTRING SELECTION is NP-complete

The decision problem [DISTINGUISHING SUBSTRING SELECTION](distinguishing-substring-selection-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DISTINGUISHING SUBSTRING SELECTION belongs to NP](distinguishing-substring-selection-mem-n.md), and [SAT reduces to DISTINGUISHING SUBSTRING SELECTION](sat-dec-poly-many-one-red-distinguishing.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Distinguishing Substring Selection Dec](distinguishing-substring-selection-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DISTINGUISHING SUBSTRING SELECTION belongs to NP](distinguishing-substring-selection-mem-n.md)
- [SAT reduces to DISTINGUISHING SUBSTRING SELECTION](sat-dec-poly-many-one-red-distinguishing.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Lanctot, Li, Ma, Wang and Zhang (2003); Gramm, Guo and Niedermeier (2006).
