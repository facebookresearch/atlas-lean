# INDEPENDENT SET ON PURE-3-DIR GRAPHS is NP-complete

The decision problem INDEPENDENT SET ON PURE-3-DIR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDEPENDENT SET on PURE-3-DIR graphs belongs to NP](independent-set-pure-three-dir-mem-np.md), and [SAT reduces to INDEPENDENT SET on PURE-3-DIR graphs](sat-dec-poly-many-one-red-independent-se-6.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDEPENDENT SET ON PURE-3-DIR GRAPHS as a decision problem](independent-set-pure-three-dir-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDEPENDENT SET on PURE-3-DIR graphs belongs to NP](independent-set-pure-three-dir-mem-np.md)
- [SAT reduces to INDEPENDENT SET on PURE-3-DIR graphs](sat-dec-poly-many-one-red-independent-se-6.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Kratochvíl and J. Nešetřil, "INDEPENDENT SET and CLIQUE problems in intersection-defined classes of graphs", Commentationes Mathematicae Universitatis Carolinae 31(1) (1990), 85-93, http://dml.cz/dmlcz/106821 (Theorem 1).
- J. Kratochvíl and J. Matoušek, "Intersection graphs of segments", Journal of Combinatorial Theory, Series B 62 (1994), 289-315, doi:10.1006/jctb.1994.1071 (recognition of PURE-k-DIR is in NP).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class PURE-3-DIR (gc_868), problem Independent set: NP-complete.
