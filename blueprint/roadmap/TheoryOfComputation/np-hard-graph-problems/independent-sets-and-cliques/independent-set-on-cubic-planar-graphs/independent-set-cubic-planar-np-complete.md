# INDEPENDENT SET on cubic planar graphs is NP-complete

The decision problem INDEPENDENT SET on cubic planar graphs belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDEPENDENT SET on cubic planar graphs belongs to NP](independent-set-cubic-planar-mem-np.md), and [SAT reduces to INDEPENDENT SET on cubic planar graphs](sat-dec-poly-many-one-red-independent-se.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDEPENDENT SET on cubic planar graphs as a decision problem](independent-set-cubic-planar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDEPENDENT SET on cubic planar graphs belongs to NP](independent-set-cubic-planar-mem-np.md)
- [SAT reduces to INDEPENDENT SET on cubic planar graphs](sat-dec-poly-many-one-red-independent-se.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT20] INDEPENDENT SET, comment: "Remains NP-complete for cubic planar graphs [Garey, Johnson, and Stockmeyer, 1976], [Garey and Johnson, 1977a], [Maier and Storer, 1977]".
- B. Mohar, "Face covers and the genus problem for apex graphs", Journal of Combinatorial Theory, Series B 82(1) (2001), 102-117, doi:10.1006/jctb.2000.2026, Theorem 4.1(a).
