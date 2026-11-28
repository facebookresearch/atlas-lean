# SHORTEST COMMON SUPERSTRING over a binary alphabet is NP-complete

The decision problem [SHORTEST COMMON SUPERSTRING over a binary alphabet](shortest-common-superstring-binary-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SHORTEST COMMON SUPERSTRING over a binary alphabet belongs to NP](shortest-common-superstring-binary-mem-n.md), and [SAT reduces to SHORTEST COMMON SUPERSTRING over a binary alphabet](sat-dec-poly-many-one-red-shortest-commo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Shortest Common Superstring Binary Dec](shortest-common-superstring-binary-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SHORTEST COMMON SUPERSTRING over a binary alphabet belongs to NP](shortest-common-superstring-binary-mem-n.md)
- [SAT reduces to SHORTEST COMMON SUPERSTRING over a binary alphabet](sat-dec-poly-many-one-red-shortest-commo.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR9], comment; Gallant, Maier, and Storer (1980).
