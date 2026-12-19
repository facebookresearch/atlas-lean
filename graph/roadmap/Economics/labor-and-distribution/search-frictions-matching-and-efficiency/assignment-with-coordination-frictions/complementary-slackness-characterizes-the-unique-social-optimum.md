
# The complementary slackness conditions characterize the social optimum, which is unique

In the [assignment economy with coordination frictions](assignment-economy-with-coordination-frictions.md), assume that $x_{m,n}$ is strictly increasing in the worker's type $m \in \{0, 1, \dots, M\}$ for every firm type $n$, that is $0 = x_{0,n} < x_{1,n} < \cdots < x_{M,n}$. Then:

1. if a feasible array $q$ and shadow values $v$ satisfy the complementary slackness conditions, then $q$ is a social optimum;
2. there is at most one social optimum.

## Depends on

- [Assignment economy with coordination frictions](assignment-economy-with-coordination-frictions.md)

## Proof depends on

- [Convex KKT conditions are sufficient](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/is-min-on-of-karush-kuhn-tucker-convex.md): used for part 1, with $E = \mathbb R^{M \times N}$, the convex function $f = -Y$ and the affine, hence convex, constraints $h_m(q) \le 0$ and $-h_m(q) \le 0$ for $h_m(q) = \sum_n \nu_n q_{m,n} - \mu_m$, and $-q_{m,n} \le 0$. Write $g_{m,n} = \partial Y / \partial q_{m,n}(q) \ge 0$. The conditions give $v_m \nu_n \ge g_{m,n}$ for every $n$, so $v_m \ge 0$. Take multiplier $v_m$ on $h_m \le 0$, $0$ on $-h_m \le 0$, and $\nu_n v_m - g_{m,n} \ge 0$ on $-q_{m,n} \le 0$. Complementary slackness holds because $h_m(q) = 0$ and because $\nu_n v_m = g_{m,n}$ whenever $q_{m,n} > 0$. Stationarity reads $-g_{m,n} + \nu_n v_m - (\nu_n v_m - g_{m,n}) = 0$. The cited page makes $q$ a minimizer of $-Y$, that is a maximizer of $Y$, over the feasible arrays.
- [Aggregate output as a weighted sum of exponentials of the queues](output-as-a-weighted-sum-of-exponentials.md): $Y$ is differentiable, and $g_{m,n}$ is $\nu_n$ times the marginal product in the conditions.
- [Aggregate output is strictly concave in the queues](output-is-strictly-concave-in-the-queues.md): $-Y$ is convex, as part 1 needs. For uniqueness in part 2, if $q \ne q'$ were both social optima, their midpoint would be feasible, because the feasible set is convex, and strictly better than both.

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): Proposition 1 with the Lagrangian (5) and condition (6) in Section III, and its proof in the Appendix. The source states that the conditions are necessary and sufficient and that the social optimum is unique; this page states sufficiency and uniqueness. As on the strict concavity page, this page states the monotonicity condition explicitly as strict monotonicity on $\{0, 1, \dots, M\}$ with $x_{0,n} = 0$, which includes $x_{1,n} > 0$.
