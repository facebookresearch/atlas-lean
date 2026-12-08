# MINIMUM BISECTION on unit disk graphs is NP-complete

The decision problem MINIMUM BISECTION on unit disk graphs belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM BISECTION on unit disk graphs belongs to NP](min-bisection-unit-disk-graphs-mem-np.md), and [SAT reduces to MINIMUM BISECTION on unit disk graphs](sat-dec-poly-many-one-red-min-bisection-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MINIMUM BISECTION on unit disk graphs as a decision problem](min-bisection-unit-disk-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM BISECTION on unit disk graphs belongs to NP](min-bisection-unit-disk-graphs-mem-np.md)
- [SAT reduces to MINIMUM BISECTION on unit disk graphs](sat-dec-poly-many-one-red-min-bisection-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Díaz and G. B. Mertzios, "Minimum bisection is NP-hard on unit disk graphs", Information and Computation 256 (2017), 83-92, doi:10.1016/j.ic.2017.04.010 (conference version MFCS 2014, LNCS 8635, 251-262, doi:10.1007/978-3-662-44465-8_22; preprint arXiv:1404.0117).
