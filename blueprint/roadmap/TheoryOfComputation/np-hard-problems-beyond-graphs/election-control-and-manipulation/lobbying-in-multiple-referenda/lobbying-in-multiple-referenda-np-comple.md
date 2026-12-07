# LOBBYING IN MULTIPLE REFERENDA is NP-complete

The decision problem LOBBYING IN MULTIPLE REFERENDA is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Christian, Fellows, Rosamond, and Slinko (2007); Erdélyi, Fernau, Goldsmith, Mattei,
Raible, and Rothe (arXiv:0906.4431).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LOBBYING IN MULTIPLE REFERENDA belongs to NP](lobbying-in-multiple-referenda-mem-np.md), and [SAT reduces to LOBBYING IN MULTIPLE REFERENDA](sat-dec-poly-many-one-red-lobbying-in-mu.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem LOBBYING IN MULTIPLE REFERENDA](lobbying-in-multiple-referenda-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LOBBYING IN MULTIPLE REFERENDA belongs to NP](lobbying-in-multiple-referenda-mem-np.md)
- [SAT reduces to LOBBYING IN MULTIPLE REFERENDA](sat-dec-poly-many-one-red-lobbying-in-mu.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
