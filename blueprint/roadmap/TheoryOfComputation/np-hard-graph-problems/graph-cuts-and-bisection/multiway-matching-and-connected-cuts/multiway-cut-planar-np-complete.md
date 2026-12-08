# MULTIWAY CUT FOR PLANAR GRAPHS is NP-complete

The decision problem MULTIWAY CUT FOR PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIWAY CUT ON PLANAR GRAPHS belongs to NP](multiway-cut-planar-mem-np.md), and [SAT reduces to MULTIWAY CUT ON PLANAR GRAPHS](sat-dec-poly-many-one-red-multiway-cut-p.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTIWAY CUT FOR PLANAR GRAPHS as a decision problem](multiway-cut-planar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIWAY CUT ON PLANAR GRAPHS belongs to NP](multiway-cut-planar-mem-np.md)
- [SAT reduces to MULTIWAY CUT ON PLANAR GRAPHS](sat-dec-poly-many-one-red-multiway-cut-p.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. Dahlhaus, D. S. Johnson, C. H. Papadimitriou, P. D. Seymour and M. Yannakakis, "The complexity of multiterminal cuts", SIAM Journal on Computing 23(4) (1994), 864-894, doi:10.1137/S0097539792225297 (the planar problem is NP-hard when the number of terminals is not fixed).
- M. Johnson, B. Martin, S. Pandey, D. Paulusma, S. Smith and E. J. van Leeuwen, "Edge multiway cut and node multiway cut are hard for planar subcubic graphs", 19th Scandinavian Symposium on Algorithm Theory (SWAT 2024), LIPIcs 294 (2024), 29:1-29:17, doi:10.4230/LIPIcs.SWAT.2024.29 (Theorem 1.1: unweighted EDGE MULTIWAY CUT is NP-complete for planar subcubic graphs).
