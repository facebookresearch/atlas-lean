# UNIFORM SPARSEST CUT is NP-complete

The decision problem UNIFORM SPARSEST CUT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIFORM SPARSEST CUT belongs to NP](uniform-sparsest-cut-mem-np.md), and [SAT reduces to UNIFORM SPARSEST CUT](sat-dec-poly-many-one-red-uniform-sparse.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNIFORM SPARSEST CUT as a decision problem](uniform-sparsest-cut-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIFORM SPARSEST CUT belongs to NP](uniform-sparsest-cut-mem-np.md)
- [SAT reduces to UNIFORM SPARSEST CUT](sat-dec-poly-many-one-red-uniform-sparse.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. W. Matula and F. Shahrokhi, "Sparsest cuts and bottlenecks in graphs", Discrete Applied Mathematics 27 (1990), 113-123, doi:10.1016/0166-218X(90)90133-W.
- A. Gupta, K. Talwar and D. Witmer, "Sparsest cut on bounded treewidth graphs: algorithms and hardness results", STOC 2013, doi:10.1145/2488608.2488644 (Section 1, recording the result).
