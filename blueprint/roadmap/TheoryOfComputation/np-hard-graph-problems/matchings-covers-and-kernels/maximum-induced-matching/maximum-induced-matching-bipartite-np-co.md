# INDUCED MATCHING ON BIPARTITE GRAPHS is NP-complete

The decision problem INDUCED MATCHING ON BIPARTITE GRAPHS is NP-complete: it belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Cameron (1989); Stockmeyer and Vazirani (1982).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDUCED MATCHING belongs to NP on bipartite graphs](maximum-induced-matching-bipartite-mem-n.md), and [SAT reduces to INDUCED MATCHING on bipartite graphs](sat-dec-poly-many-one-red-maximum-induce.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem INDUCED MATCHING ON BIPARTITE GRAPHS](maximum-induced-matching-bipartite-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDUCED MATCHING belongs to NP on bipartite graphs](maximum-induced-matching-bipartite-mem-n.md)
- [SAT reduces to INDUCED MATCHING on bipartite graphs](sat-dec-poly-many-one-red-maximum-induce.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
