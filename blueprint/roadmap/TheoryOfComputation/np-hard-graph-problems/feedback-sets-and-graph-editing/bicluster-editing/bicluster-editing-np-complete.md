# BICLUSTER EDITING is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a bipartite graph with sides $\{0, \dots, p - 1\}$ and $\{0, \dots, q - 1\}$, given by an edge list without repeated pairs, and a natural number $K$, decide whether adding and deleting at most $K$ pairs $(u, v)$ with $u$ and $v$ on different sides turns it into a graph whose connected components are all bicliques (single vertices allowed).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BICLUSTER EDITING belongs to NP](bicluster-editing-mem-np.md), and [SAT reduces to BICLUSTER EDITING](sat-dec-poly-many-one-red-bicluster-edit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BICLUSTER EDITING as a decision problem](bicluster-editing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BICLUSTER EDITING belongs to NP](bicluster-editing-mem-np.md)
- [SAT reduces to BICLUSTER EDITING](sat-dec-poly-many-one-red-bicluster-edit.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. Amit, "The bicluster graph editing problem", M.Sc. thesis, Tel Aviv University (2004), supervised by R. Shamir (Section 1.4: the definitions of bicluster graphs, bicluster editing sets and BICLUSTER GRAPH EDITING; Chapter 2, Theorem: "Bicluster Graph Editing is NP-complete", by a reduction from exact cover by 3-sets).
