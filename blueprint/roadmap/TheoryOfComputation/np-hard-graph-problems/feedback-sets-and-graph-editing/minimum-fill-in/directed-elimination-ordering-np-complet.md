# DIRECTED ELIMINATION ORDERING is NP-complete

The DIRECTED ELIMINATION ORDERING decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIRECTED ELIMINATION ORDERING belongs to NP](directed-elimination-ordering-mem-np.md), and [SAT reduces to DIRECTED ELIMINATION ORDERING](sat-dec-poly-many-one-red-directed-elimi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DIRECTED ELIMINATION ORDERING as a decision problem](directed-elimination-ordering-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIRECTED ELIMINATION ORDERING belongs to NP](directed-elimination-ordering-mem-np.md)
- [SAT reduces to DIRECTED ELIMINATION ORDERING](sat-dec-poly-many-one-red-directed-elimi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT46] DIRECTED ELIMINATION ORDERING.
- D. J. Rose and R. E. Tarjan, "Algorithmic aspects of vertex elimination on directed graphs", SIAM Journal on Applied Mathematics 34 (1978), 176-197, doi:10.1137/0134014.
