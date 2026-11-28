# SHORTEST COMMON SUPERSTRING with strings of length at most `8` and no repeated symbols is NP-complete

The decision problem [SHORTEST COMMON SUPERSTRING with strings of length at most `8` and no repeated symbols](shortest-common-superstring-short-repeti.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SHORTEST COMMON SUPERSTRING with strings of length at most `8` and no repeated symbols belongs to NP](shortest-common-superstring-short-repeti-2.md), and [SAT reduces to SHORTEST COMMON SUPERSTRING with strings of length at most `8` and no repeated symbols](sat-dec-poly-many-one-red-shortest-commo-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Shortest Common Superstring Short Repetition Free Dec](shortest-common-superstring-short-repeti.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SHORTEST COMMON SUPERSTRING with strings of length at most `8` and no repeated symbols belongs to NP](shortest-common-superstring-short-repeti-2.md)
- [SAT reduces to SHORTEST COMMON SUPERSTRING with strings of length at most `8` and no repeated symbols](sat-dec-poly-many-one-red-shortest-commo-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR9], comment (Maier and Storer, 1977); Gallant, Maier and Storer (1980).
