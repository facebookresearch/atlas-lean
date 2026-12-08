# UPPER DOMINATION is NP-complete

The decision problem UPPER DOMINATION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UPPER DOMINATION belongs to NP](upper-domination-mem-np.md), and [SAT reduces to UPPER DOMINATION](sat-dec-poly-many-one-red-upper-dominati.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UPPER DOMINATION as a decision problem](upper-domination-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UPPER DOMINATION belongs to NP](upper-domination-mem-np.md)
- [SAT reduces to UPPER DOMINATION](sat-dec-poly-many-one-red-upper-dominati.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- G. A. Cheston, G. Fricke, S. T. Hedetniemi and D. P. Jacobs, "On the computational complexity of upper fractional domination", Discrete Applied Mathematics 27(3) (1990), 195-207, doi:10.1016/0166-218X(90)90065-K.
