# SHUFFLE OF SEVERAL STRINGS is NP-complete

The decision problem [SHUFFLE OF SEVERAL STRINGS](shuffle-of-several-strings-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SHUFFLE OF SEVERAL STRINGS belongs to NP](shuffle-of-several-strings-mem-np.md), and [SAT reduces to SHUFFLE OF SEVERAL STRINGS](sat-dec-poly-many-one-red-shuffle-of-sev.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Shuffle Of Several Strings Dec](shuffle-of-several-strings-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SHUFFLE OF SEVERAL STRINGS belongs to NP](shuffle-of-several-strings-mem-np.md)
- [SAT reduces to SHUFFLE OF SEVERAL STRINGS](sat-dec-poly-many-one-red-shuffle-of-sev.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Warmuth and Haussler (1984); Mansfield (1983).
