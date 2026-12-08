# ACYCLIC COLORING is NP-complete

The decision problem ACYCLIC COLORING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ACYCLIC COLORING belongs to NP](acyclic-coloring-mem-np.md), and [SAT reduces to ACYCLIC COLORING](sat-dec-poly-many-one-red-acyclic-colori.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ACYCLIC COLORING as a decision problem](acyclic-coloring-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ACYCLIC COLORING belongs to NP](acyclic-coloring-mem-np.md)
- [SAT reduces to ACYCLIC COLORING](sat-dec-poly-many-one-red-acyclic-colori.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. F. Coleman and J.-Y. Cai, "The cyclic coloring problem and estimation of sparse Hessian matrices", SIAM Journal on Algebraic and Discrete Methods 7(2) (1986), 221-235, doi:10.1137/0607026, Theorem 3.1.
- A. V. Kostochka, *Upper bounds of chromatic functions of graphs* (in Russian), doctoral thesis, Novosibirsk (1978).
- Shalu M. A. and C. Antony, "Hardness transitions and uniqueness of acyclic colouring", Discrete Applied Mathematics 345 (2024), 77-98, doi:10.1016/j.dam.2023.11.030, Section 1.
