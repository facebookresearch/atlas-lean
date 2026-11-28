# CENTER STRING under the edit distance is NP-complete

The decision problem [CENTER STRING under the edit distance](center-string-edit-distance-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CENTER STRING under the edit distance belongs to NP](center-string-edit-distance-mem-np.md), and [SAT reduces to CENTER STRING under the edit distance](sat-dec-poly-many-one-red-center-string.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Center String Edit Distance Dec](center-string-edit-distance-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CENTER STRING under the edit distance belongs to NP](center-string-edit-distance-mem-np.md)
- [SAT reduces to CENTER STRING under the edit distance](sat-dec-poly-many-one-red-center-string.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Nicolas and Rivals (2003, 2005).
