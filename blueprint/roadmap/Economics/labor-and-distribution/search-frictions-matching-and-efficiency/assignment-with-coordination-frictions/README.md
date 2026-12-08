
# Assignment with coordination frictions

In Shimer's economy, where heterogeneous workers apply to heterogeneous jobs but identical workers must use identical application strategies, when output is strictly increasing in the worker's type, starting from a positive output $x_{1,n} > 0$ of the least productive type, a feasible queue array that satisfies the complementary slackness conditions maximizes aggregate output, and the output-maximizing queues exist and are unique.

## Idea

Anonymity makes every type-$m$ worker randomize over job types, so each job faces Poisson queues of applicants and hires the best one. Summation by parts writes output as a constant minus a positive combination of $e^{-Q_{m,n}}$, where $Q_{m,n}$ is the queue of applicants at least as good as type $m$. Since $e^{-t}$ is strictly convex and each $Q$ is linear in the queues, output is strictly concave. The planner's problem is then a concave program with linear constraints, and the complementary slackness conditions are its KKT conditions. The source's decentralization of the optimum as a competitive search equilibrium (its Proposition 2), and its comparative statics under supermodularity and without comparative advantage (its Propositions 3–6), are not stated here.

## Statements

- [The complementary slackness conditions characterize the social optimum, which is unique](complementary-slackness-characterizes-the-unique-social-optimum.md)
- [Aggregate output is strictly concave in the queues](output-is-strictly-concave-in-the-queues.md)
- [Aggregate output as a weighted sum of exponentials of the queues](output-as-a-weighted-sum-of-exponentials.md)
- [Assignment economy with coordination frictions](assignment-economy-with-coordination-frictions.md): the economy, the planner's problem and the complementary slackness conditions

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551>
