# EQUIVALENCE DELETION is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given variables $0, \dots, n - 1$, a list $C$ of equivalences between literals over them and a positive integer $K$, decide whether some truth assignment leaves at most $K$ of the equivalences unsatisfied.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EQUIVALENCE DELETION belongs to NP](equivalence-deletion-mem-np.md), and [SAT reduces to EQUIVALENCE DELETION](sat-dec-poly-many-one-red-equivalence-de.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EQUIVALENCE DELETION as a decision problem](equivalence-deletion-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EQUIVALENCE DELETION belongs to NP](equivalence-deletion-mem-np.md)
- [SAT reduces to EQUIVALENCE DELETION](sat-dec-poly-many-one-red-equivalence-de.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MINIMUM EQUIVALENCE DELETION.
- N. Garg, V. V. Vazirani and M. Yannakakis, "Approximate max-flow min-(multi)cut theorems and their applications", SIAM J. Comput. 25 (1996), 235-251, doi:10.1137/S0097539793243016 (the problem as 2CNF≡ clause deletion).
- M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems", Theoret. Comput. Sci. 1 (1976), 237-267, doi:10.1016/0304-3975(76)90059-1 (SIMPLE MAX CUT, Garey and Johnson (1979), [ND16]).
