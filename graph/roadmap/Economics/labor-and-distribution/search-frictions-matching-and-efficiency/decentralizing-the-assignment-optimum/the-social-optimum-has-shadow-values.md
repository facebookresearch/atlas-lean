# The social optimum has shadow values

In the [assignment economy with coordination frictions](../assignment-with-coordination-frictions/assignment-economy-with-coordination-frictions.md), assume that $x_{m,n}$ is strictly increasing in the worker's type $m \in \{0, 1, \dots, M\}$ for every firm type $n$, that is $0 = x_{0,n} < x_{1,n} < \cdots < x_{M,n}$. If $q$ is a social optimum, then there are shadow values $v \in \mathbb R^M$ such that $q$ and $v$ satisfy the complementary slackness conditions.

## Depends on

- [Assignment economy with coordination frictions](../assignment-with-coordination-frictions/assignment-economy-with-coordination-frictions.md)

## Proof depends on

- [Aggregate output as a weighted sum of exponentials of the queues](../assignment-with-coordination-frictions/output-as-a-weighted-sum-of-exponentials.md): $Y$ is differentiable on $\mathbb R^{M \times N}$, and $\partial Y/\partial q_{m,n}$ is $\nu_n$ times the marginal product in the conditions.
- [Karush–Kuhn–Tucker conditions with mixed constraints under LICQ](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md): applied to minimizing $-Y$ on the finite-dimensional space $\mathbb R^{M \times N}$ with inequality constraints $g_{m,n}(q) = -q_{m,n} \le 0$ and equality constraints $h_m(q) = \sum_n \nu_n q_{m,n} - \mu_m = 0$.

*Hypotheses.* The constraints are affine, so they are differentiable and $C^1$. A social optimum maximizes $Y$ on the feasible set, so it is a local minimum of $-Y$ there. For LICQ, suppose

$$\sum_m a_m\, dh_m - \sum_{(m,n) \text{ active}} b_{m,n}\, e^*_{m,n} = 0,$$

where $e^*_{m,n}$ is the coordinate functional and $(m,n)$ is active when $q_{m,n} = 0$. The coefficient of $e^*_{m,n}$ is $a_m \nu_n$ minus $b_{m,n}$ when $(m,n)$ is active. For each $m$ some $q_{m,n} > 0$, because $\sum_n \nu_n q_{m,n} = \mu_m > 0$; that coordinate is inactive, so $a_m \nu_n = 0$ and $a_m = 0$ since $\nu_n > 0$. Then every $b_{m,n} = 0$. *Conclusion.* The theorem gives $\lambda_{m,n} \ge 0$ with $\lambda_{m,n} q_{m,n} = 0$ and free $\mu'_m$ with

$$-\frac{\partial Y}{\partial q_{m,n}} - \lambda_{m,n} + \mu'_m \nu_n = 0 \quad \text{for all } m, n.$$

Put $v_m = \mu'_m$. Dividing by $\nu_n > 0$,

$$v_m = \frac{1}{\nu_n} \frac{\partial Y}{\partial q_{m,n}} + \frac{\lambda_{m,n}}{\nu_n},$$

which is at least the marginal product, with equality whenever $q_{m,n} > 0$. These are the complementary slackness conditions. The monotonicity of $x_{m,n}$ in $m$ is not used for this direction.

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): Proposition 1 and condition (6) in Section III. The source states that the conditions are necessary and sufficient; this page states the necessity, which the existence of a competitive search equilibrium uses.
