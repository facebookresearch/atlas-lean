# FIXED-POINT-FREE AUTOMORPHISM is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph $G$ on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, decide whether $G$ has an automorphism that fixes no vertex, that is, a bijection $f$ of the vertices preserving adjacency and non-adjacency with $f(v) \ne v$ for every vertex $v$ (the graph with no vertices is a yes-instance).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FIXED-POINT-FREE AUTOMORPHISM belongs to NP](fixed-point-free-automorphism-mem-np.md), and [SAT reduces to FIXED-POINT-FREE AUTOMORPHISM](sat-dec-poly-many-one-red-fixed-point-fr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FIXED-POINT-FREE AUTOMORPHISM as a decision problem](fixed-point-free-automorphism-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FIXED-POINT-FREE AUTOMORPHISM belongs to NP](fixed-point-free-automorphism-mem-np.md)
- [SAT reduces to FIXED-POINT-FREE AUTOMORPHISM](sat-dec-poly-many-one-red-fixed-point-fr.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Lubiw, "Some NP-complete problems similar to graph isomorphism", SIAM Journal on Computing 10 (1981), 11-21, doi:10.1137/0210002.
- A. Abiad, G. Coutinho, E. Juliano, V. F. dos Santos and S. Zeijlemaker, "Computing fixed point free automorphisms of graphs", arXiv:2603.26006 (2026), Section 1.
