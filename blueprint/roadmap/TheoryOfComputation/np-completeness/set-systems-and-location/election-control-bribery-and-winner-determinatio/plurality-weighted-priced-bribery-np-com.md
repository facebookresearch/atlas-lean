# PLURALITY-WEIGHTED-PRICED BRIBERY is NP-complete

PLURALITY-WEIGHTED-PRICED BRIBERY is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Faliszewski, Hemaspaandra and Hemaspaandra (2009), Theorem 3.2.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLURALITY-WEIGHTED-$BRIBERY belongs to NP](plurality-weighted-priced-bribery-mem-np.md), and [SAT reduces to PLURALITY-WEIGHTED-$BRIBERY](sat-dec-poly-many-one-red-plurality-weig.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PLURALITY-WEIGHTED-$BRIBERY as a decision problem](plurality-weighted-priced-bribery-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLURALITY-WEIGHTED-$BRIBERY belongs to NP](plurality-weighted-priced-bribery-mem-np.md)
- [SAT reduces to PLURALITY-WEIGHTED-$BRIBERY](sat-dec-poly-many-one-red-plurality-weig.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
