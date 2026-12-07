# DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS is NP-complete

The DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS belongs to NP](directed-maximum-length-bounded-disjoint-4-2.md), and [SAT reduces to DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS](sat-dec-poly-many-one-red-directed-maxim.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS as a decision problem](directed-maximum-length-bounded-disjoint-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS belongs to NP](directed-maximum-length-bounded-disjoint-4-2.md)
- [SAT reduces to DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS](sat-dec-poly-many-one-red-directed-maxim.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND41] MAXIMUM LENGTH-BOUNDED DISJOINT PATHS, p. 217, comment ("The same results hold if G is a directed graph and the paths must be directed paths").
- A. Itai, Y. Perl, and Y. Shiloach, "The complexity of finding maximum disjoint paths with length constraints", Networks 12 (1982), 277-286, doi:10.1002/net.3230120306.
