# TREEWIDTH ON DUALLY CHORDAL GRAPHS is NP-complete

The decision problem TREEWIDTH ON DUALLY CHORDAL GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TREEWIDTH OF DUALLY CHORDAL GRAPHS belongs to NP](treewidth-dually-chordal-mem-np.md), and [SAT reduces to TREEWIDTH OF DUALLY CHORDAL GRAPHS](sat-dec-poly-many-one-red-treewidth-dual.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TREEWIDTH ON DUALLY CHORDAL GRAPHS as a decision problem](treewidth-dually-chordal-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TREEWIDTH OF DUALLY CHORDAL GRAPHS belongs to NP](treewidth-dually-chordal-mem-np.md)
- [SAT reduces to TREEWIDTH OF DUALLY CHORDAL GRAPHS](sat-dec-poly-many-one-red-treewidth-dual.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Brandstädt, V. D. Chepoi and F. F. Dragan, "The algorithmic use of hypertree structure and maximum neighborhood orderings", Discrete Applied Mathematics 82 (1998), 43-77, doi:10.1016/S0166-218X(97)00125-X (Section 9, Theorem 9.2: "The problem of computing the treewidth of a dually chordal graph is NP-complete.").
- S. Arnborg, D. G. Corneil and A. Proskurowski, "Complexity of finding embeddings in a k-tree", SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024 (NP-completeness of TREEWIDTH on all graphs, the source problem of the reduction).
