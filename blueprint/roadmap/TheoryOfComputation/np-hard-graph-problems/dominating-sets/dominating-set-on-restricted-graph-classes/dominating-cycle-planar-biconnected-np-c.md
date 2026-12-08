# DOMINATING CYCLE ON 2-CONNECTED PLANAR GRAPHS is NP-complete

The decision problem DOMINATING CYCLE ON 2-CONNECTED PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING CYCLE on planar 2-connected graphs belongs to NP](dominating-cycle-planar-biconnected-mem.md), and [SAT reduces to DOMINATING CYCLE on planar 2-connected graphs](sat-dec-poly-many-one-red-dominating-cyc.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING CYCLE ON 2-CONNECTED PLANAR GRAPHS as a decision problem](dominating-cycle-planar-biconnected-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING CYCLE on planar 2-connected graphs belongs to NP](dominating-cycle-planar-biconnected-mem.md)
- [SAT reduces to DOMINATING CYCLE on planar 2-connected graphs](sat-dec-poly-many-one-red-dominating-cyc.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 5 (1984), 147-160, doi:10.1016/0196-6774(84)90045-2, Section 3 (the DOMINATING SET [GT2] variant whose dominating set must form a cycle: "NP-complete for planar 2-connected graphs, but solvable in polynomial time for outerplanar graphs"), crediting A. Proskurowski and M. M. Sysło, "Minimum dominating cycles in outerplanar graphs", Internat. J. Comput. Inform. Sci. 10 (1981), 127-139, doi:10.1007/BF00977745.
- H. Eto, H. Kawahara, E. Miyano and N. Nonoue, "Complexity of the minimum single dominating cycle problem for graph classes", IEICE Trans. Inf. & Syst. E101-D (2018), 574-581, doi:10.1587/transinf.2017FCP0007, Section 1 (the definition, and the hardness on planar graphs attributed to Proskurowski and Sysło).
