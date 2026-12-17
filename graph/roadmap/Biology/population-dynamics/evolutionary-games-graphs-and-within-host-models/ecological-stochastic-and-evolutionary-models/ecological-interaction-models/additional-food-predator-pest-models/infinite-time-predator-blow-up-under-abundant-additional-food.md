# Infinite-time predator blow-up under abundant additional food

**Model.** A pest population $x(t)$ with logistic growth (carrying capacity $\gamma>0$) is consumed by an introduced predator $y(t)$ with a Holling type II response, while the predator is also supplied with additional food of quantity $\xi>0$ and quality parameter $\alpha\ge0$ (handling-time ratio). In nondimensional form

$$\frac{dx}{dt}=x\Big(1-\frac x\gamma\Big)-\frac{xy}{1+\alpha\xi+x},\qquad \frac{dy}{dt}=\frac{\beta xy}{1+\alpha\xi+x}+\frac{\beta\xi y}{1+\alpha\xi+x}-\delta y,$$

with conversion efficiency $\beta>0$ and predator death rate $\delta>0$.

**Theorem.** Assume the additional food is of high quality, $\beta-\delta\alpha>0$, and abundant, $\xi>\dfrac{\delta}{\beta-\delta\alpha}$, and that $\beta>\delta$. Then every solution with positive initial condition satisfies

$$(x(t),y(t))\to(0,\infty)\qquad(t\to\infty),$$

so the pest is driven to extinction only asymptotically (never in finite time) while the predator population grows without bound.

For $\beta<\delta<\beta\xi/(1+\alpha\xi)$, and when $y\ne0$, the predator's rate of change vanishes exactly at $x=x^*$, where $x^*=(\beta\xi-\delta(1+\alpha\xi))/(\delta-\beta)>0$.

## Remarks

The source's claims beyond the statement above. Parshad et al. state the limiting behaviour without assuming $\beta>\delta$, but invoke that inequality at the start of their proof (arXiv:2208.00153v1, §2.4, Theorem 2.2 and its proof). The two stated inequalities alone do not guarantee the limit.

## Expansion

At $x=0$ the predator equation reduces to $\dot y=y\big(\beta\xi/(1+\alpha\xi)-\delta\big)$, whose growth rate is positive exactly when $\xi(\beta-\delta\alpha)>\delta$. With $\beta>\delta$ as well, the per-capita predator growth rate $\big((\beta-\delta)x+\beta\xi-\delta(1+\alpha\xi)\big)/(1+\alpha\xi+x)$ is positive for every $x\ge0$, hence bounded below by a positive constant on the bounded range of $x$, so $y$ grows exponentially; in turn the predation term $xy/(1+\alpha\xi+x)$ forces $x\to0$. To see why $x$ cannot reach zero in finite time, put $M=\max\{x(0),\gamma\}$. Logistic comparison gives $x\le M$, so $\dot x\ge x\big(1-M/\gamma-y/(1+\alpha\xi)\big)$. Integrating this lower bound on the per-capita growth rate gives $x>0$ on every finite interval. Hence the classical claim that sufficiently much high-quality additional food eradicates the pest relies on an unbounded predator population, which is not a pragmatic biocontrol strategy and motivates density-dependent predator mortality induced by the additional food.

## Sources

- R. D. Parshad, S. Wickramsooriya, K. Antwi-Fordjour and A. Banerjee, *Additional food causes predator "explosion" - unless the predators compete*, arXiv:2208.00153v1 (2022), §2.3, Eq. (2) (model with type II response), and §2.4, Theorem 2.2 and its proof, <https://arxiv.org/abs/2208.00153v1>.
- Rana D. Parshad, Sureni Wickramasooriya, Kwadwo Antwi-Fordjour and Aniket Banerjee, "Additional Food Causes Predators to Explode — Unless the Predators Compete", International Journal of Bifurcation and Chaos 33 (2023), 2350034, <https://doi.org/10.1142/s0218127423500347> (not read; unverified).
