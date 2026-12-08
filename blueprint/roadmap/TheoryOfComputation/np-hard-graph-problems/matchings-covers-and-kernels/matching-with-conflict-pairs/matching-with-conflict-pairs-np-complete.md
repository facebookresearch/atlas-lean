# MATCHING WITH CONFLICT PAIRS is NP-complete

The decision problem MATCHING WITH CONFLICT PAIRS is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Darmann, Pferschy, Schauer and Woeginger (2011).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MATCHING WITH CONFLICT PAIRS belongs to NP](matching-with-conflict-pairs-mem-np.md), and [SAT reduces to MATCHING WITH CONFLICT PAIRS](sat-dec-poly-many-one-red-matching-with.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MATCHING WITH CONFLICT PAIRS](matching-with-conflict-pairs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MATCHING WITH CONFLICT PAIRS belongs to NP](matching-with-conflict-pairs-mem-np.md)
- [SAT reduces to MATCHING WITH CONFLICT PAIRS](sat-dec-poly-many-one-red-matching-with.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
