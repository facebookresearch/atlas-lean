# CONJUNCTIVE BOOLEAN QUERY is NP-complete

The decision problem [CONJUNCTIVE BOOLEAN QUERY](conjunctive-boolean-query-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONJUNCTIVE BOOLEAN QUERY belongs to NP](conjunctive-boolean-query-mem-np.md), and [CLIQUE reduces to CONJUNCTIVE BOOLEAN QUERY](clique-dec-poly-many-one-red-conjunctive.md), a reduction in the direction from CLIQUE to this problem. Since CLIQUE is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Conjunctive Boolean Query Dec](conjunctive-boolean-query-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONJUNCTIVE BOOLEAN QUERY belongs to NP](conjunctive-boolean-query-mem-np.md)
- [CLIQUE reduces to CONJUNCTIVE BOOLEAN QUERY](clique-dec-poly-many-one-red-conjunctive.md)
- [CLIQUE is NP-complete](../../../graph-covering-and-domination/clique-independent-set-and-vertex-cover/part-08/clique-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR31]; Chandra and Merlin (1977).
