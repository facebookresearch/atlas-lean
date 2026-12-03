# Linear-normal supply function market

A homogeneous good is supplied by $n \ge 2$ sellers. Seller $i$ has cost $C(x_i; \theta_i) = \theta_i x_i + \frac{\lambda}{2}x_i^2$
with $\lambda \ge 0$, and demand comes from inverse demand $P(y) = \alpha - \beta y$ with $\alpha, \beta > 0$. The cost
parameters $(\theta_1, \dots, \theta_n)$ each have mean $\bar\theta$, $\alpha > \bar\theta > 0$, and
variance $\sigma_\theta^2 > 0$, with $\operatorname{cov}[\theta_i, \theta_j] = \rho\,\sigma_\theta^2$ for $i \neq j$ and
$\rho \in [-(n-1)^{-1}, 1]$. Seller $i$ privately observes the signal $s_i = \theta_i + \varepsilon_i$, where the
$\varepsilon_i$ have mean $0$ and variance $\sigma_\varepsilon^2 \ge 0$ and are uncorrelated with one another and with the
$\theta_j$, and the vector $(\theta_1, \dots, \theta_n, \varepsilon_1, \dots, \varepsilon_n)$ is jointly normal; so the
$\varepsilon_i$ are independent of one another and of $(\theta_1, \dots, \theta_n)$.

A strategy for seller $i$ is a supply schedule $X(s_i, \cdot)$ giving its output at each price. Given the schedules, the
price $p$ clears the market, $p = P\bigl(\sum_j X(s_j, p)\bigr)$; if there is no clearing price the market shuts down,
and if there are several the one with the largest volume is chosen. Seller $i$'s profit is
$p\,X(s_i, p) - C(X(s_i, p); \theta_i)$, and it maximizes its expected profit conditional on $s_i$ and $p$. A *supply
function equilibrium* (SFE) is a symmetric linear Bayesian equilibrium of this game: all sellers use
$X(s_i, p) = b - a s_i + c p$ for constants $a, b, c$ with $1 + \beta(n - 1)c > 0$, and each seller's schedule maximizes its conditional expected
profit, price by price, given the others' schedules.

## Depends on

None.

## Proof depends on

None.

## Sources

- X. Vives, "Strategic supply function competition with private information", *Econometrica* 79(6):1919–1966, 2011, <https://doi.org/10.3982/ECTA8126>, Section 2 (the model, information structure, and the residual demand and equilibrium conditions of
  Section 2.1, with footnote 14 on market clearing, and the condition $1 + \beta(n - 1)c > 0$ an equilibrium must fulfill), pp. 1923–1925. The source gives the normal distributions and the
  covariances and works with the conditional expectations of a linear-Gaussian model (footnote 20); the page states
  the joint normality of the costs and signal errors that this uses.
