# PURE NASH EQUILIBRIUM in graphical games (3-bounded neighbourhood) is NP-complete

The decision problem PURE NASH EQUILIBRIUM in graphical games (3-bounded neighbourhood) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PURE NASH EQUILIBRIUM in graphical games (3-bounded neighbourhood) belongs to NP](pure-nash-graphical-games-mem-np.md), and [SAT reduces to PURE NASH EQUILIBRIUM in graphical games (3-bounded neighbourhood)](sat-dec-poly-many-one-red-pure-nash-grap.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PURE NASH EQUILIBRIUM in graphical games (3-bounded neighbourhood) as a decision problem](pure-nash-graphical-games-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PURE NASH EQUILIBRIUM in graphical games (3-bounded neighbourhood) belongs to NP](pure-nash-graphical-games-mem-np.md)
- [SAT reduces to PURE NASH EQUILIBRIUM in graphical games (3-bounded neighbourhood)](sat-dec-poly-many-one-red-pure-nash-grap.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- G. Gottlob, G. Greco and F. Scarcello, "Pure Nash equilibria: hard and easy games", Journal of Artificial Intelligence Research 24 (2005), 357-406, doi:10.1613/jair.1683, Theorem 3.1.
