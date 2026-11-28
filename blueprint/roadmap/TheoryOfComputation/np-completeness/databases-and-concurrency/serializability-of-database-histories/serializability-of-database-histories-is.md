# SERIALIZABILITY OF DATABASE HISTORIES is NP-complete

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SERIALIZABILITY OF DATABASE HISTORIES belongs to NP](serializability-of-database-histories-me.md), and [SAT reduces to SERIALIZABILITY OF DATABASE HISTORIES](sat-dec-poly-many-one-red-serializabilit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SERIALIZABILITY OF DATABASE HISTORIES belongs to NP](serializability-of-database-histories-me.md)
- [SAT reduces to SERIALIZABILITY OF DATABASE HISTORIES](sat-dec-poly-many-one-red-serializabilit.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR33]; Papadimitriou (1979), Theorem 1.
