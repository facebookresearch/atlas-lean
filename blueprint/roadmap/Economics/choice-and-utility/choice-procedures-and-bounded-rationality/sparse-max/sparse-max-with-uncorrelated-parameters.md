# Sparse max with uncorrelated parameters

In the setting of the [sparse max operator](sparse-max-operator.md) with $\kappa > 0$, define the attention function $\mathcal A_\alpha : [0, \infty) \to [0, 1]$ by

$$\mathcal A_\alpha(\sigma^2) = \sup\Big[\arg\min_{m \in [0, 1]} \tfrac12 (m - 1)^2 \sigma^2 + m^\alpha\Big]$$

(the largest minimizer). Suppose the agent views the $x_i$ as uncorrelated, $\sigma_{ij} = 0$ for $i \ne j$, with standard deviations $\sigma_i$. Then, taking the largest minimizer in each coordinate, the perceived parameters are

$$x^s_i = x_i\, \mathcal A_\alpha\Big(\frac{\sigma_i^2\, |a_{x_i}^\top u_{aa}\, a_{x_i}|}{\kappa}\Big), \qquad i = 1, \dots, n,$$

and the action is $a^s = \arg\max_a u(a, x^s)$. For instance $\mathcal A_1(\sigma^2) = \max(1 - 1/\sigma^2, 0)$ and $\mathcal A_2(\sigma^2) = \sigma^2 / (2 + \sigma^2)$.

## Depends on

- [Sparse max operator](sparse-max-operator.md)

## Proof depends on

- [Convexity implies a positive semidefinite Hessian](../../../../Analysis/convex-analysis-and-variations/second-order-condition-for-convexity/hessian-nonneg-of-convex-on.md) (applied to $-u(\cdot, 0)$, which is convex in $a$)

## Sources

- X. Gabaix, "A sparsity-based model of bounded rationality", *Quarterly Journal of Economics* 129(4) (2014), 1661–1710, <https://doi.org/10.1093/qje/qju024>, Section II.A, the attention function, footnote 19, Proposition 1 with (8), and the examples of Figure I (page image of p. 1671). The page assumes $\kappa > 0$ and makes explicit that the largest minimizer is taken, as in the definition of $\mathcal A_\alpha$. In the source, the text before Proposition 1 (pp. 1670–1671) reduces the one-variable case of (6) to the attention function, and with $\sigma_{ij} = 0$ problem (6) splits into $n$ such one-variable problems,

    $$\min_{m_i \in [0,1]} \frac12 (1 - m_i)^2 \Lambda_{ii} + \kappa m_i^\alpha$$

    with $\Lambda_{ii} = -\sigma_i^2\, a_{x_i}^\top u_{aa} a_{x_i}$, whose largest minimizer is $\mathcal A_\alpha(\Lambda_{ii}/\kappa)$ after dividing by $\kappa$. The source's $|a_{x_i} u_{aa} a_{x_i}|$ equals $-a_{x_i}^\top u_{aa} a_{x_i}$ because $u_{aa}$ is negative semidefinite ($u$ is concave in $a$), which is the one outside fact used.
