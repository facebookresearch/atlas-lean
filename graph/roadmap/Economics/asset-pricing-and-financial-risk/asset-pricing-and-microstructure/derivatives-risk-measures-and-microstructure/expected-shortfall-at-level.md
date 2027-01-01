# Expected shortfall at level alpha

Expected shortfall at level $\alpha$ averages the value-at-risk of a position over all levels in its lower $\alpha$-tail. It is the standard coherent, law-invariant tail risk measure that refines value-at-risk.

**Setting.** Let $(\Omega,\mathcal{F},\mathbb{P})$ be a probability space and $X\in L^1(\mathbb{P})$ the discounted terminal value of a position, gains positive. For $u\in(0,1)$ the value-at-risk is

$$
\operatorname{VaR}_u(X)=\inf\{m\in\mathbb{R}:\mathbb{P}(X+m<0)\le u\}=-q_X^+(u),
$$

where $q_X^+(u)=\inf\{x\in\mathbb{R}:\mathbb{P}(X\le x)>u\}$ is the upper $u$-quantile; it is finite for every $u\in(0,1)$.

**Definition (Expected shortfall).** For a level $\alpha\in(0,1]$,

$$
\operatorname{ES}_\alpha(X)=\frac{1}{\alpha}\int_0^\alpha \operatorname{VaR}_u(X)\,\mathrm{d}u .
$$

The integral is finite because $\int_0^1|q_X^+(u)|\,\mathrm{d}u=\mathbb{E}|X|$. The level $\alpha=0$ is excluded; as $\alpha\downarrow0$ the value increases to $\operatorname{ess\,sup}(-X)$, possibly $+\infty$. At $\alpha=1$ one gets $\operatorname{ES}_1(X)=-\mathbb{E}[X]$.

**Equivalent tail form.** For any $\alpha$-quantile $x_\alpha$ of $X$, meaning $\mathbb{P}(X<x_\alpha)\le\alpha\le\mathbb{P}(X\le x_\alpha)$,

$$
\operatorname{ES}_\alpha(X)=-\frac{1}{\alpha}\Big(\mathbb{E}\big[X\,\mathbf{1}_{\{X<x_\alpha\}}\big]+x_\alpha\big(\alpha-\mathbb{P}(X<x_\alpha)\big)\Big),
$$

which equals $-\mathbb{E}[X\mid X<x_\alpha]$ when $\mathbb{P}(X<x_\alpha)=\alpha$. Upper and lower quantiles differ only on countably many levels, so the quantile convention does not affect the integral.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Acerbi and D. Tasche, On the coherence of expected shortfall, Journal of Banking and Finance 26 (2002), 1487-1503 (original tail-mean definition).
- Related record on recovering the terminal-payoff distribution whose quantiles form the integrand: [D. T. Breeden and R. H. Litzenberger, Prices of state-contingent claims implicit in option prices, Journal of Business 51 (1978), 621-651](https://doi.org/10.1086/296025).
