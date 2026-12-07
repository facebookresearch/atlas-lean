# DODGSON SCORE is NP-complete

The decision problem DODGSON SCORE belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DODGSON SCORE belongs to NP](dodgson-score-mem-np.md), and [SAT reduces to DODGSON SCORE](sat-dec-poly-many-one-red-dodgson-score.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DODGSON SCORE as a decision problem](dodgson-score-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DODGSON SCORE belongs to NP](dodgson-score-mem-np.md)
- [SAT reduces to DODGSON SCORE](sat-dec-poly-many-one-red-dodgson-score.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. J. Bartholdi III, C. A. Tovey and M. A. Trick, "Voting schemes for which it can be difficult to tell who won the election", Social Choice and Welfare 6 (1989), 157-165, doi:10.1007/BF00303169.
- E. Hemaspaandra, L. A. Hemaspaandra and J. Rothe, "Exact analysis of Dodgson elections: Lewis Carroll's 1876 voting system is complete for parallel access to NP", Journal of the ACM 44 (1997), 806-825, doi:10.1145/268999.269002 (arXiv:cs/9907036), Section 3 (the decision problem DodgsonScore and its NP-completeness, due to Bartholdi, Tovey and Trick).
