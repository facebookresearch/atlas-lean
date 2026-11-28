# LINEAR CLIQUE-WIDTH is NP-complete

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LINEAR CLIQUE-WIDTH belongs to NP](linear-clique-width-mem-np.md), and [SAT reduces to LINEAR CLIQUE-WIDTH](sat-dec-poly-many-one-red-linear-clique.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem LINEAR CLIQUE-WIDTH](linear-clique-width-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LINEAR CLIQUE-WIDTH belongs to NP](linear-clique-width-mem-np.md)
- [SAT reduces to LINEAR CLIQUE-WIDTH](sat-dec-poly-many-one-red-linear-clique.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Fellows, Rosamond, Rotics and Szeider (2005), Theorem 1 with `r = 1`.
