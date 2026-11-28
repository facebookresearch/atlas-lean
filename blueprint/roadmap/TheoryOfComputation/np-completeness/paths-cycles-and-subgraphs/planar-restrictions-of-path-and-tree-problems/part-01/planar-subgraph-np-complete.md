# PLANAR SUBGRAPH is NP-complete

PLANAR SUBGRAPH is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [GT27]; Liu and Geldmacher (1979); Yannakakis (1978), Theorem 11.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLANAR SUBGRAPH belongs to NP](../part-02/planar-subgraph-mem-np.md), and [SAT reduces to PLANAR SUBGRAPH](../part-02/sat-dec-poly-many-one-red-planar-subgrap.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PLANAR SUBGRAPH as a decision problem](planar-subgraph-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLANAR SUBGRAPH belongs to NP](../part-02/planar-subgraph-mem-np.md)
- [SAT reduces to PLANAR SUBGRAPH](../part-02/sat-dec-poly-many-one-red-planar-subgrap.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
