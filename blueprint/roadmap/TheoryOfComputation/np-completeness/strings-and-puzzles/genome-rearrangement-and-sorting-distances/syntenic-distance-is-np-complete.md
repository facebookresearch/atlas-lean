# SYNTENIC DISTANCE is NP-complete

The decision problem [SYNTENIC DISTANCE](syntenic-distance-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SYNTENIC DISTANCE belongs to NP](syntenic-distance-mem-np.md), and [SAT reduces to SYNTENIC DISTANCE](sat-dec-poly-many-one-red-syntenic-dista.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Syntenic Distance Dec](syntenic-distance-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SYNTENIC DISTANCE belongs to NP](syntenic-distance-mem-np.md)
- [SAT reduces to SYNTENIC DISTANCE](sat-dec-poly-many-one-red-syntenic-dista.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- DasGupta, Jiang, Kannan, Li and Sweedyk (1998), Theorem 3.1.
