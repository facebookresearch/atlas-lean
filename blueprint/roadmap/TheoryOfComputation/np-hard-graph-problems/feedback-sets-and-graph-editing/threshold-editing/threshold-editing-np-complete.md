# THRESHOLD EDITING is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, and a natural number $K$, decide whether adding and deleting at most $K$ edges in total turns it into a threshold graph.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [THRESHOLD EDITING belongs to NP](threshold-editing-mem-np.md), and [SAT reduces to THRESHOLD EDITING](sat-dec-poly-many-one-red-threshold-edit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THRESHOLD EDITING as a decision problem](threshold-editing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [THRESHOLD EDITING belongs to NP](threshold-editing-mem-np.md)
- [SAT reduces to THRESHOLD EDITING](sat-dec-poly-many-one-red-threshold-edit.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. G. Drange, M. S. Dregi, D. Lokshtanov and B. D. Sullivan, "On the threshold of intractability", Journal of Computer and System Sciences 124 (2022), 1-25, doi:10.1016/j.jcss.2021.09.003 (conference version: ESA 2015, LNCS 9294, 411-423).
