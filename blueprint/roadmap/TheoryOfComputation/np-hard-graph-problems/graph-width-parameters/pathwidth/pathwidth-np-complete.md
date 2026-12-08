# PATHWIDTH is NP-complete

The decision problem PATHWIDTH belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATHWIDTH belongs to NP](pathwidth-mem-np.md), and [SAT reduces to PATHWIDTH](sat-dec-poly-many-one-red-pathwidth.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PATHWIDTH as a decision problem](pathwidth-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PATHWIDTH belongs to NP](pathwidth-mem-np.md)
- [SAT reduces to PATHWIDTH](sat-dec-poly-many-one-red-pathwidth.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Ohtsuki, H. Mori, E. S. Kuh, T. Kashiwabara and T. Fujisawa, "One-dimensional logic gate assignment and interval graphs", IEEE Transactions on Circuits and Systems 26 (1979), 675-684, doi:10.1109/TCS.1979.1084695 (minimum clique number interval augmentation is NP-complete).
- T. Kashiwabara and T. Fujisawa, "NP-completeness of the problem of finding a minimum-clique-number interval graph containing a given graph as a subgraph", Proc. IEEE International Symposium on Circuits and Systems (1979), 657-660.
