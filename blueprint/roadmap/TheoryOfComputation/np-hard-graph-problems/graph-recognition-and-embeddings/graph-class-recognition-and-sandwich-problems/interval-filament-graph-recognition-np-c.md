# RECOGNITION OF INTERVAL FILAMENT GRAPHS is NP-complete

The decision problem RECOGNITION OF INTERVAL FILAMENT GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECOGNITION OF INTERVAL FILAMENT GRAPHS belongs to NP](part-03/interval-filament-graph-recognition-mem.md), and [SAT reduces to RECOGNITION OF INTERVAL FILAMENT GRAPHS](part-03/sat-dec-poly-many-one-red-interval-filam.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [RECOGNITION OF INTERVAL FILAMENT GRAPHS as a decision problem](interval-filament-graph-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECOGNITION OF INTERVAL FILAMENT GRAPHS belongs to NP](part-03/interval-filament-graph-recognition-mem.md)
- [SAT reduces to RECOGNITION OF INTERVAL FILAMENT GRAPHS](part-03/sat-dec-poly-many-one-red-interval-filam.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Pergel, "Recognition of polygon-circle graphs and graphs of interval filaments is NP-complete", Graph-Theoretic Concepts in Computer Science (WG 2007), LNCS 4769 (2007), 238-247, doi:10.1007/978-3-540-74839-7_23.
- F. Gavril, "Maximum weight independent sets and cliques in intersection graphs of filaments", Information Processing Letters 73 (2000), 181-188, doi:10.1016/S0020-0190(00)00025-9 (the class).
