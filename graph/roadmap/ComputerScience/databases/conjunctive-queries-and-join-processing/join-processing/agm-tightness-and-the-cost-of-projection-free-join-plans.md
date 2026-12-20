# AGM tightness and the cost of projection-free join plans

This node collects the tightness of the AGM output-size bound and the separation between join plans
and worst-case optimal join algorithms.

## Expansion

- **Empty triangle.** The even-$N$ example with $N$ tuples per input, $N^2/4+N/2$ tuples per pairwise join and no answers needs a settling source: Example 2.2 of the preprint differs from Example 1 of the published paper.
- **General separation.** For arbitrarily large queries $Q$ with a fractional cover of weight $2$ and arbitrarily large databases $D$, the family in Theorem 7 needs an output count including complementary attributes, a choice of $|D|$ relative to $|Q|$ giving every join plan for $Q$ a subplan of size at least $|D|^{c\log_2 |Q|}$ for an explicit $c>0$, and a polynomial bound in $|Q|\,|D|$ on the prefix join-project plan's intermediate results.
- **Materialization cost.** For a plan on a database $D$, the sum of $1+\mathrm{arity}(v)(1+|R_v(D)|)$ over nodes $v$ with result $R_v(D)$ and output arity $\mathrm{arity}(v)$ needs both a bound for the prefix plan on that family and a separate link to running time, since Fact 5 concerns individual operations.

## Depends on

- [AGM output-size bound for join queries](agm-output-size-bound-for-join-queries.md)
- [Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Join plans and join-project plans](../tractable-conjunctive-queries/join-processing-proof-ingredients/agm-tightness-and-join-plans/join-plans-and-join-project-plans.md)

## Proof depends on

- [Tightness of the AGM bound for an optimal fractional edge cover](../tractable-conjunctive-queries/join-processing-proof-ingredients/agm-tightness-and-join-plans/agm-tightness-for-an-optimal-cover.md)
- [AGM lower bound in terms of the total number of input tuples](../tractable-conjunctive-queries/join-processing-proof-ingredients/agm-tightness-and-join-plans/agm-lower-bound-by-total-input-size.md)
- [Quadratic pairwise joins for a triangle with odd input sizes](../tractable-conjunctive-queries/join-processing-proof-ingredients/agm-tightness-and-join-plans/triangle-quadratic-pairwise-joins.md)
- [A join-project plan from a fractional cover bound](../tractable-conjunctive-queries/join-processing-proof-ingredients/agm-tightness-and-join-plans/join-project-plan-evaluation-time.md)

## Sources

- A. Atserias, M. Grohe and D. Marx, *Size Bounds and Query Plans for Relational Joins*, SIAM J. Comput. 42(4) (2013), author version [arXiv:1711.03860v1](https://arxiv.org/abs/1711.03860v1), §1, p. 3; §3.1, Lemma 4, pp. 7–8; §3.2, Fact 5 and Theorem 6, pp. 8–9, and Theorem 7 and Lemma 8, pp. 9–10.
- H. Q. Ngo, E. Porat, C. Ré and A. Rudra, [*Worst-case Optimal Join Algorithms*](https://arxiv.org/pdf/1203.1952v1), arXiv:1203.1952v1 (2012), Example 2.2, p. 6 (preprint, even input sizes).
- H. Q. Ngo, E. Porat, C. Ré and A. Rudra, [*Worst-case Optimal Join Algorithms*](https://cse.buffalo.edu/faculty/atri/papers/algos/paper49.Ngo.pdf), PODS 2012, §2.1, Example 1, p. 40 (odd input sizes).
