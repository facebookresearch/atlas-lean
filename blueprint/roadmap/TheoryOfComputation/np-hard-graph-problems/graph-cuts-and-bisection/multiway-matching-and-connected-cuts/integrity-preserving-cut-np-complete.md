# INTEGRITY PRESERVING CUT is NP-complete

The decision problem INTEGRITY PRESERVING CUT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTEGRITY PRESERVING CUT belongs to NP](integrity-preserving-cut-mem-np.md), and [3SAT reduces to INTEGRITY PRESERVING CUT](sat3-dec-poly-many-one-red-integrity-pre.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INTEGRITY PRESERVING CUT as a decision problem](integrity-preserving-cut-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTEGRITY PRESERVING CUT belongs to NP](integrity-preserving-cut-mem-np.md)
- [3SAT reduces to INTEGRITY PRESERVING CUT](sat3-dec-poly-many-one-red-integrity-pre.md)
- [3SAT is NP-complete](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982), 182-195, doi:10.1016/0196-6774(82)90018-9, problem [5] INTEGRITY PRESERVING CUT (reference: M. Luby, private communication; transformation from 3SAT).
- P. van 't Hof, D. Paulusma and G. J. Woeginger, "Partitioning graphs into connected parts", Theoretical Computer Science 410 (2009), 4834-4843, doi:10.1016/j.tcs.2009.06.028.
