# COUNTRY ROAD is NP-complete

The COUNTRY ROAD decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COUNTRY ROAD belongs to NP](country-road-mem-np.md), and [SAT reduces to COUNTRY ROAD](sat-dec-poly-many-one-red-country-road.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COUNTRY ROAD as a decision problem](country-road-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COUNTRY ROAD belongs to NP](country-road-mem-np.md)
- [SAT reduces to COUNTRY ROAD](sat-dec-poly-many-one-red-country-road.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Ishibashi, Y. Sato and S. Iwata, "NP-completeness of two pencil puzzles: Yajilin and Country Road", Utilitas Mathematica 88 (2012), 237-246.
- H. Tang, "A framework for loop and path puzzle satisfiability NP-hardness results", arXiv:2202.02046 (2022), Section 3.7.
