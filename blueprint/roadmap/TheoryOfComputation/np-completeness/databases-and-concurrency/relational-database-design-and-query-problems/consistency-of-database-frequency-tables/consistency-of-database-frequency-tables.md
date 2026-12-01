# CONSISTENCY OF DATABASE FREQUENCY TABLES is NP-complete

The decision problem [CONSISTENCY OF DATABASE FREQUENCY TABLES](frequency-tables-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONSISTENCY OF DATABASE FREQUENCY TABLES belongs to NP](frequency-tables-mem-np.md), and [3SAT reduces to CONSISTENCY OF DATABASE FREQUENCY TABLES](sat3-dec-poly-many-one-red-frequency-tab.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Frequency Tables Dec](frequency-tables-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONSISTENCY OF DATABASE FREQUENCY TABLES belongs to NP](frequency-tables-mem-np.md)
- [3SAT reduces to CONSISTENCY OF DATABASE FREQUENCY TABLES](sat3-dec-poly-many-one-red-frequency-tab.md)
- [3SAT is NP-complete](../../../satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR35] (Reiss, 1977b).
