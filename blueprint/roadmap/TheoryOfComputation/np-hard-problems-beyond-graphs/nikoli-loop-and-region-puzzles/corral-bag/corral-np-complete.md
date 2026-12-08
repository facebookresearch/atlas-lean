# CORRAL (BAG) is NP-complete

The CORRAL (BAG) decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CORRAL (BAG) belongs to NP](corral-mem-np.md), and [SAT reduces to CORRAL (BAG)](sat-dec-poly-many-one-red-corral.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CORRAL (BAG) as a decision problem](corral-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CORRAL (BAG) belongs to NP](corral-mem-np.md)
- [SAT reduces to CORRAL (BAG)](sat-dec-poly-many-one-red-corral.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. Friedman, "Corral puzzles are NP-complete", manuscript, Stetson University (2002), https://erich-friedman.github.io/papers/corral.pdf.
