# POLARITY OF (2K₂, C₅)-FREE GRAPHS is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph on $\{0, \dots, n - 1\}$ with no induced $2K_2$ and no induced $C_5$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, decide whether its vertex set can be split into a part inducing a complete multipartite graph and a part inducing a disjoint union of cliques.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [POLARITY OF (2K₂, C₅)-FREE GRAPHS belongs to NP](polarity-two-ktwo-cfive-free-mem-np.md), and [SAT reduces to POLARITY OF (2K₂, C₅)-FREE GRAPHS](sat-dec-poly-many-one-red-polarity-two-k.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [POLARITY OF (2K₂, C₅)-FREE GRAPHS as a decision problem](polarity-two-ktwo-cfive-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [POLARITY OF (2K₂, C₅)-FREE GRAPHS belongs to NP](polarity-two-ktwo-cfive-free-mem-np.md)
- [SAT reduces to POLARITY OF (2K₂, C₅)-FREE GRAPHS](sat-dec-poly-many-one-red-polarity-two-k.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. B. Le and R. Nevries, "Complexity and algorithms for recognizing polar and monopolar graphs", Theoretical Computer Science 528 (2014), 1-11, doi:10.1016/j.tcs.2014.01.032 (recognizing polar graphs is NP-complete on {2K₂, C₅}-free co-planar graphs).
