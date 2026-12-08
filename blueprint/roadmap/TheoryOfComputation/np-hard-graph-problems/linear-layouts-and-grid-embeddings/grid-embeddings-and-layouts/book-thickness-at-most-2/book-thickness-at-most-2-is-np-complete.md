# BOOK THICKNESS AT MOST 2 is NP-complete

The decision problem [BOOK THICKNESS AT MOST 2](book-thickness-two-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BOOK THICKNESS AT MOST 2 belongs to NP](book-thickness-two-mem-np.md), and [SAT reduces to BOOK THICKNESS AT MOST 2](sat-dec-poly-many-one-red-book-thickness.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Book Thickness Two Dec](book-thickness-two-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BOOK THICKNESS AT MOST 2 belongs to NP](book-thickness-two-mem-np.md)
- [SAT reduces to BOOK THICKNESS AT MOST 2](sat-dec-poly-many-one-red-book-thickness.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- F. R. K. Chung, F. T. Leighton and A. L. Rosenberg, "Embedding graphs in books: a layout problem with applications to VLSI design", SIAM Journal on Algebraic and Discrete Methods 8 (1987), 33-58, doi:10.1137/0608002 (Corollary 4.4: "The problem of deciding 2-page embeddability is NP-complete", from A. Wigderson, "The complexity of the Hamiltonian circuit problem for maximal planar graphs", Technical Report 298, EECS Department, Princeton University, 1982).
