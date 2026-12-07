# MINIMUM CUT LINEAR ARRANGEMENT is NP-complete

The decision problem MINIMUM CUT LINEAR ARRANGEMENT is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [GT44] (Gavril 1977); Monien and Sudborough (1988).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM CUT LINEAR ARRANGEMENT belongs to NP](minimum-cut-linear-arrangement-mem-np.md), and [SAT reduces to MINIMUM CUT LINEAR ARRANGEMENT](sat-dec-poly-many-one-red-minimum-cut-li-6.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM CUT LINEAR ARRANGEMENT](minimum-cut-linear-arrangement-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM CUT LINEAR ARRANGEMENT belongs to NP](minimum-cut-linear-arrangement-mem-np.md)
- [SAT reduces to MINIMUM CUT LINEAR ARRANGEMENT](sat-dec-poly-many-one-red-minimum-cut-li-6.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
