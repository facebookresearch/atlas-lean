# RATIO CUT is NP-complete

The decision problem RATIO CUT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RATIO-CUT belongs to NP](ratio-cut-mem-np.md), and [SAT reduces to RATIO-CUT](sat-dec-poly-many-one-red-ratio-cut.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [RATIO CUT as a decision problem](ratio-cut-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RATIO-CUT belongs to NP](ratio-cut-mem-np.md)
- [SAT reduces to RATIO-CUT](sat-dec-poly-many-one-red-ratio-cut.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, MINIMUM RATIO-CUT.
- D. W. Matula and F. Shahrokhi, "Sparsest cuts and bottlenecks in graphs", Discrete Applied Mathematics 27 (1990), 113-123, doi:10.1016/0166-218X(90)90133-W.
- A. Gupta, K. Talwar and D. Witmer, "Sparsest cut on bounded treewidth graphs: algorithms and hardness results", STOC 2013, 281-290, doi:10.1145/2488608.2488644 (Section 1, recording the result).
