# ROMAN DOMINATION is NP-complete

The decision problem ROMAN DOMINATION belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ROMAN DOMINATION belongs to NP](roman-domination-mem-np.md), and [SAT reduces to ROMAN DOMINATION](sat-dec-poly-many-one-red-roman-dominati.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ROMAN DOMINATION as a decision problem](roman-domination-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ROMAN DOMINATION belongs to NP](roman-domination-mem-np.md)
- [SAT reduces to ROMAN DOMINATION](sat-dec-poly-many-one-red-roman-dominati.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Ernie J. Cockayne, Paul A. Dreyer Jr., Sandra M. Hedetniemi, and Stephen T. Hedetniemi, "Roman domination in graphs", Discrete Mathematics 278 (2004), 11-22.
