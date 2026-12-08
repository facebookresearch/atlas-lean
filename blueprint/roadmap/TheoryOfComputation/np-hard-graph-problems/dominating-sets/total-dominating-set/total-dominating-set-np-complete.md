# TOTAL DOMINATING SET is NP-complete

The decision problem TOTAL DOMINATING SET belongs to
NP, and every decision problem in NP reduces to TOTAL DOMINATING SET by a polynomial-time
many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TOTAL DOMINATING SET belongs to NP](total-dominating-set-mem-np.md), and [SAT reduces to TOTAL DOMINATING SET](sat-dec-poly-many-one-red-total-dominati.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem TOTAL DOMINATING SET](total-dominating-set-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TOTAL DOMINATING SET belongs to NP](total-dominating-set-mem-np.md)
- [SAT reduces to TOTAL DOMINATING SET](sat-dec-poly-many-one-red-total-dominati.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Ernie J. Cockayne, R. M. Dawes, and Stephen T. Hedetniemi, "Total domination in graphs", Networks 10 (1980), 211-219; Renu Laskar, John Pfaff, Sandra M. Hedetniemi, and Stephen T. Hedetniemi, "On the algorithmic complexity of total domination", SIAM Journal on Algebraic and Discrete Methods 5 (1984), 420-425.
