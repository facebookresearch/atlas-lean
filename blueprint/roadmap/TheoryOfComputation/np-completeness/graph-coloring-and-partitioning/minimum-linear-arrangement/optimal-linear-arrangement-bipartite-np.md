# OPTIMAL LINEAR ARRANGEMENT for bipartite graphs is NP-complete

OPTIMAL LINEAR ARRANGEMENT for bipartite graphs is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [GT42]; Even and Shiloach (1975).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPTIMAL LINEAR ARRANGEMENT for bipartite graphs belongs to NP](optimal-linear-arrangement-bipartite-mem.md), and [SAT reduces to OPTIMAL LINEAR ARRANGEMENT for bipartite graphs](sat-dec-poly-many-one-red-optimal-linear.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [OPTIMAL LINEAR ARRANGEMENT for bipartite graphs as a decision problem](optimal-linear-arrangement-bipartite-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPTIMAL LINEAR ARRANGEMENT for bipartite graphs belongs to NP](optimal-linear-arrangement-bipartite-mem.md)
- [SAT reduces to OPTIMAL LINEAR ARRANGEMENT for bipartite graphs](sat-dec-poly-many-one-red-optimal-linear.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
