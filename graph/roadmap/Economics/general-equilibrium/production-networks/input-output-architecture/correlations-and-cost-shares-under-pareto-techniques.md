# Correlations and cost shares under Pareto techniques

Under the hypotheses of [customers and employment under Pareto techniques](customers-and-employment-under-pareto-techniques.md), write $n_j$ for $j$'s number of customers and $l_j$ for its employment.

**Theorem.**

1. Among techniques used in equilibrium:
    - $\operatorname{Cov}(\log q_{b(\varphi)}, \log q_{s(\varphi)}) = 0$;
    - $\operatorname{Cov}(n_{b(\varphi)}, n_{s(\varphi)}) = 0$;
    - $\operatorname{Cov}(l_{b(\varphi)}, l_{s(\varphi)}) > 0$.
2. In a countably stable equilibrium with transfers $\tau(\varphi) = \beta S(\varphi)$, as in [surplus transfers in countably stable equilibria](surplus-transfers-in-countably-stable-equilibria.md), the aggregate cost share of intermediates is $\dfrac{\alpha + \beta/\zeta}{1 + \beta/\zeta}$. Average revenue among entrepreneurs with efficiency $q$ is

    $$\Bigl[\frac{\varepsilon}{\varepsilon-1}\Bigl(\frac qQ\Bigr)^{\varepsilon-1} + \frac{\alpha + \beta/\zeta}{1-\alpha}\cdot\frac m\theta q^{\alpha\zeta}\Bigr]wL.$$

## Depends on

- [Customers and employment under Pareto techniques](customers-and-employment-under-pareto-techniques.md)
- [Surplus transfers in countably stable equilibria](surplus-transfers-in-countably-stable-equilibria.md)

## Proof depends on

- [Customers and employment under Pareto techniques](customers-and-employment-under-pareto-techniques.md)
- [Surplus transfers in countably stable equilibria](surplus-transfers-in-countably-stable-equilibria.md)

## Proof sketch

A proof must:

- for part 1, show that a used technique's buyer efficiency has a distribution independent of the supplier's efficiency, by computing

    $$\Pr(q_b < q \mid q_s,\ \text{used}) = \frac{\int_{z_0}^{q/q_s^{\alpha}}\tilde F(zq_s^{\alpha})\,dH(z)}{\int_{z_0}^{\infty}\tilde F(zq_s^{\alpha})\,dH(z)}$$

    under Assumption 2. Customer counts depend only on own efficiency, which gives the zero covariances. Employment is positively correlated because a supplier's labor scales with its customers' sizes;

- for part 2, enumerate techniques by buyers and by suppliers to equate total transfers, compute the expected surplus under the Fréchet distribution, and add the household's spending.

## Sources

- E. Oberfield, "A theory of input–output architecture", *Econometrica* 86(2):559–589, 2018, <https://doi.org/10.3982/ECTA10731>: Section 4.3, Proposition 6; Section 4.4, Proposition 7 and equation (15). Pages 582–586.
