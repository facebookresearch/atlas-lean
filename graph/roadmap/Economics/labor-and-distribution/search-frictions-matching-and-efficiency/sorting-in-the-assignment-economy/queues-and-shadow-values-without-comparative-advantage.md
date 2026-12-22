# Queues and shadow values without comparative advantage

In the [assignment economy with coordination frictions](../assignment-with-coordination-frictions/assignment-economy-with-coordination-frictions.md), assume that there is [no comparative advantage](production-without-comparative-advantage.md), $x_{m,n} = h_m k_n$, with $0 = h_0 < h_1 < \cdots < h_M$ and $0 < k_1 \le \cdots \le k_N$. Put $\bar k_{M+1} = k_N$. Then:

1. for $m = M, M-1, \dots, 1$ in turn, there is exactly one $\bar k_m \in (0, \bar k_{m+1})$ with

    $$ \mu_m = \sum_{n=1}^{N} \nu_n \bigl( \min\{\log \bar k_{m+1}, \log k_n\} - \min\{\log \bar k_m, \log k_n\} \bigr), $$

    so that $0 < \bar k_1 < \cdots < \bar k_M < k_N$;

2. the array

    $$ q_{m,n} = \min\{\log \bar k_{m+1}, \log k_n\} - \min\{\log \bar k_m, \log k_n\} $$

    is the unique social optimum, and with $v_m = \sum_{m'=1}^{m} \bar k_{m'} (h_{m'} - h_{m'-1})$ it satisfies the complementary slackness conditions;

3. $q_{m,n} > 0$ if and only if $k_n > \bar k_m$, and $q_{m,n} = \log(\bar k_{m+1}/\bar k_m)$ whenever $k_n \ge \bar k_{m+1}$.

By [the decentralization result](../decentralizing-the-assignment-optimum/competitive-search-equilibrium-decentralizes-the-social-optimum.md), these are the queues and expected incomes of every competitive search equilibrium.

## Depends on

- [Production without comparative advantage](production-without-comparative-advantage.md)
- [Assignment economy with coordination frictions](../assignment-with-coordination-frictions/assignment-economy-with-coordination-frictions.md)
- [Competitive search equilibrium of the assignment economy](../decentralizing-the-assignment-optimum/competitive-search-equilibrium-of-the-assignment-economy.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): for part 1, the right-hand side is a continuous function of $\bar k_m > 0$, at most $0$ for $\bar k_m \ge \bar k_{m+1}$, strictly decreasing on $(0, \bar k_{m+1})$ because some $k_n = k_N > \bar k_m$ there, and unbounded above as $\bar k_m \to 0$. Since $\mu_m > 0$, it takes the value $\mu_m$ exactly once, inside $(0, \bar k_{m+1})$.
- [The complementary slackness conditions characterize the social optimum, which is unique](../assignment-with-coordination-frictions/complementary-slackness-characterizes-the-unique-social-optimum.md): for part 2. Summing $\nu_n q_{m,n}$ over $n$ gives feasibility. The sum telescopes to $Q_{m,n} = \log k_n - \min\{\log \bar k_m, \log k_n\}$, because $\bar k_{M+1} = k_N \ge k_n$, so $e^{-Q_{m,n}} = \min\{\bar k_m, k_n\}/k_n$. Summation by parts writes the marginal product as

    $$\sum_{m' \le m} e^{-Q_{m',n}} (x_{m',n} - x_{m'-1,n}) = \sum_{m' \le m} \min\{\bar k_{m'}, k_n\} (h_{m'} - h_{m'-1}).$$

    This is at most $v_m$, with equality when $k_n \ge \bar k_m$, in particular when $q_{m,n} > 0$. Part 3 reads off the formula.
- [A competitive search equilibrium decentralizes the social optimum](../decentralizing-the-assignment-optimum/competitive-search-equilibrium-decentralizes-the-social-optimum.md): for the last sentence of the statement: in every competitive search equilibrium the queues are the social optimum and the expected incomes are its shadow values.

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): Proposition 5 in Section VI and its proof in the Appendix (the queue identity (A2)). The source assumes increasing vectors $h$ and $k$; this page states $h_0 = 0 < h_1 < \cdots < h_M$, the strict monotonicity used by the planner's results, and $k_1 > 0$, which the logarithms require.
