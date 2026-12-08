# MULTIWAY CUT is NP-complete

Let MULTIWAY CUT be the decision problem that accepts exactly
the bitstrings decoding to a well-formed, feasible multiway cut instance: a simple undirected graph
on the vertices $0, \dots, n-1$, a list of distinct terminal vertices and a bound $K$ such that
deleting at most $K$ edges of the graph leaves no two terminals connected. Then MULTIWAY CUT is in
NP, and every decision problem in NP reduces to MULTIWAY CUT by a polynomial-time many-one
reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIWAY CUT belongs to NP](multiway-cut-mem-np.md), and [SAT reduces to MULTIWAY CUT](sat-dec-poly-many-one-red-multiway-cut.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The MULTIWAY CUT decision problem](multiway-cut-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIWAY CUT belongs to NP](multiway-cut-mem-np.md)
- [SAT reduces to MULTIWAY CUT](sat-dec-poly-many-one-red-multiway-cut.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), MULTIWAY CUT; Elias Dahlhaus, David S. Johnson, Christos H. Papadimitriou, Paul D. Seymour and Mihalis Yannakakis, "The complexity of multiterminal cuts", SIAM Journal on Computing 23 (1994), 864-894.
