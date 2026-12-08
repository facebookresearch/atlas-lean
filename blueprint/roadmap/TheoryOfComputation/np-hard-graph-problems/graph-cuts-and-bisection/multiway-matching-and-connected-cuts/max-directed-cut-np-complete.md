# MAX DIRECTED CUT is NP-complete

The decision problem MAX DIRECTED CUT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAX DIRECTED CUT belongs to NP](max-directed-cut-mem-np.md), and [SAT reduces to MAX DIRECTED CUT](sat-dec-poly-many-one-red-max-directed-c.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAX DIRECTED CUT as a decision problem](max-directed-cut-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAX DIRECTED CUT belongs to NP](max-directed-cut-mem-np.md)
- [SAT reduces to MAX DIRECTED CUT](sat-dec-poly-many-one-red-max-directed-c.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web edition (2000), problem MAXIMUM DIRECTED CUT (decision version).
- J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48(4) (2001), 798-859, doi:10.1145/502090.502098 (Definition 2.7 and Theorem 8.3 in the author's version).
- M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems", Theoretical Computer Science 1(3) (1976), 237-267, doi:10.1016/0304-3975(76)90059-1 (SIMPLE MAX CUT; M. R. Garey and D. S. Johnson, *Computers and Intractability*, W. H. Freeman (1979), problem [ND16], comment).
