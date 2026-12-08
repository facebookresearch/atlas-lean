# N-QUEENS COMPLETION is NP-complete

The decision problem N-QUEENS COMPLETION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [N-QUEENS COMPLETION belongs to NP](n-queens-completion-mem-np.md), and [SAT reduces to N-QUEENS COMPLETION](sat-dec-poly-many-one-red-n-queens-compl.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [N-QUEENS COMPLETION as a decision problem](n-queens-completion-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [N-QUEENS COMPLETION belongs to NP](n-queens-completion-mem-np.md)
- [SAT reduces to N-QUEENS COMPLETION](sat-dec-poly-many-one-red-n-queens-compl.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- I. P. Gent, C. Jefferson and P. Nightingale, "Complexity of n-Queens Completion", Journal of Artificial Intelligence Research 59 (2017), 815-848, doi:10.1613/jair.5512 (Problem 2; Theorem 37).
