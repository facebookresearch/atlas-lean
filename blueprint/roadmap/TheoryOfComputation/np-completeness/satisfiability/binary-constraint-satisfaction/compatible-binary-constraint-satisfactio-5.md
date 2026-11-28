# COMPATIBLE BINARY CONSTRAINT SATISFACTION is NP-complete

The decision problem [COMPATIBLE BINARY CONSTRAINT SATISFACTION](compatible-binary-constraint-satisfactio-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMPATIBLE BINARY CONSTRAINT SATISFACTION belongs to NP](compatible-binary-constraint-satisfactio-4.md), and [SAT reduces to COMPATIBLE BINARY CONSTRAINT SATISFACTION](sat-dec-poly-many-one-red-compatible-bin.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Compatible Binary Constraint Satisfaction Dec](compatible-binary-constraint-satisfactio-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COMPATIBLE BINARY CONSTRAINT SATISFACTION belongs to NP](compatible-binary-constraint-satisfactio-4.md)
- [SAT reduces to COMPATIBLE BINARY CONSTRAINT SATISFACTION](sat-dec-poly-many-one-red-compatible-bin.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MAXIMUM COMPATIBLE BINARY CONSTRAINT SATISFACTION; Karp (1972), CLIQUE.
