# ORIENTED k-COLORING is NP-complete for every fixed k ≥ 4

For every natural number $k \ge 4$, the decision problem ORIENTED $k$-COLORING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ORIENTED k-COLORING belongs to NP for every fixed `k ≥ 4`](oriented-coloring-mem-np.md), and [SAT reduces to ORIENTED k-COLORING for every fixed `k ≥ 4`](sat-dec-poly-many-one-red-oriented-color.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ORIENTED k-COLORING as a decision problem](oriented-coloring-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ORIENTED k-COLORING belongs to NP for every fixed `k ≥ 4`](oriented-coloring-mem-np.md)
- [SAT reduces to ORIENTED k-COLORING for every fixed `k ≥ 4`](sat-dec-poly-many-one-red-oriented-color.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- W. F. Klostermeyer and G. MacGillivray, "Homomorphisms and oriented colorings of equivalence classes of oriented graphs", Discrete Mathematics 274 (2004), 161-172, doi:10.1016/S0012-365X(03)00086-4.
- É. Sopena, "Homomorphisms and colourings of oriented graphs: An updated survey", Discrete Mathematics 339 (2016), 1993-2005, doi:10.1016/j.disc.2015.03.018 (section on complexity).
