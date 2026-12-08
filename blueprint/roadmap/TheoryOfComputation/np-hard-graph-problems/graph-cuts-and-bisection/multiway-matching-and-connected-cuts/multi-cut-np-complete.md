# MULTICUT is NP-complete

The decision problem MULTICUT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTI-CUT belongs to NP](multi-cut-mem-np.md), and [SAT reduces to MULTI-CUT](sat-dec-poly-many-one-red-multi-cut.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTICUT as a decision problem](multi-cut-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTI-CUT belongs to NP](multi-cut-mem-np.md)
- [SAT reduces to MULTI-CUT](sat-dec-poly-many-one-red-multi-cut.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MINIMUM MULTI-CUT, citing N. Garg, V. V. Vazirani and M. Yannakakis, "Approximate max-flow min-(multi)cut theorems and their applications", SIAM Journal on Computing 25(2) (1996), 235-251, doi:10.1137/S0097539793243016.
- E. Dahlhaus, D. S. Johnson, C. H. Papadimitriou, P. D. Seymour and M. Yannakakis, "The complexity of multiterminal cuts", SIAM Journal on Computing 23(4) (1994), 864-894, doi:10.1137/S0097539792225297 (MULTIWAY CUT, the special case in which `S` consists of all pairs of `k` terminals, is NP-hard already for `k = 3`).
