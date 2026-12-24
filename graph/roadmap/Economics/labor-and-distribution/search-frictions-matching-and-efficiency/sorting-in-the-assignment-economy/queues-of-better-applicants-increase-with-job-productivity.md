# Queues of better applicants increase with job productivity

In the [assignment economy with coordination frictions](../assignment-with-coordination-frictions/assignment-economy-with-coordination-frictions.md), assume that $x_{m,n}$ is strictly increasing in the worker's type $m \in \{0, 1, \dots, M\}$ for every firm type $n$, that is $0 = x_{0,n} < x_{1,n} < \cdots < x_{M,n}$, and assume that $x$ is [supermodular](supermodular-production-function.md). Let $q$ be the social optimum. Then for every worker type $m$ and firm types $n_1 < n_2$ with $Q_{m,n_1} > 0$, we have $Q_{m,n_2} > Q_{m,n_1}$.

## Depends on

- [Supermodular production function](supermodular-production-function.md)
- [Assignment economy with coordination frictions](../assignment-with-coordination-frictions/assignment-economy-with-coordination-frictions.md)

## Proof depends on

- [The complementary slackness conditions characterize the social optimum, which is unique](../assignment-with-coordination-frictions/complementary-slackness-characterizes-the-unique-social-optimum.md): the optimum is unique.
- [The social optimum has shadow values](../decentralizing-the-assignment-optimum/the-social-optimum-has-shadow-values.md): the optimum satisfies the complementary slackness conditions, which a variational argument compares across firm types; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs a complete proof written as precise steps and checked against the source: the source's Appendix argument perturbs the queues of one worker type between two firm types and compares the first-order change in output, using supermodularity. The source also derives three consequences: more productive jobs are more likely to be filled, a worker is less likely to be hired by a more productive job she applies for, and wages rise with the employer's productivity. Each is to be stated as its own page once the main statement is ready.

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): Proposition 3 in Section V and its proof in the Appendix.
