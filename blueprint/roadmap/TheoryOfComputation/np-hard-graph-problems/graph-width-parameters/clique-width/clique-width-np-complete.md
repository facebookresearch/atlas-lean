# CLIQUE-WIDTH is NP-complete

The CLIQUE-WIDTH decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLIQUE-WIDTH belongs to NP](clique-width-mem-np.md), and [SAT reduces to CLIQUE-WIDTH](sat-dec-poly-many-one-red-clique-width.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CLIQUE-WIDTH as a decision problem](clique-width-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLIQUE-WIDTH belongs to NP](clique-width-mem-np.md)
- [SAT reduces to CLIQUE-WIDTH](sat-dec-poly-many-one-red-clique-width.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Fellows, F. A. Rosamond, U. Rotics and S. Szeider, "Clique-width is NP-complete", SIAM Journal on Discrete Mathematics 23(2) (2009), 909-939, doi:10.1137/070687256.
- definition of $k$-expressions and clique-width: B. Courcelle and S. Olariu, "Upper bounds to the clique width of graphs", Discrete Applied Mathematics 101(1-3) (2000), 77-114, doi:10.1016/S0166-218X(99)00184-5.
