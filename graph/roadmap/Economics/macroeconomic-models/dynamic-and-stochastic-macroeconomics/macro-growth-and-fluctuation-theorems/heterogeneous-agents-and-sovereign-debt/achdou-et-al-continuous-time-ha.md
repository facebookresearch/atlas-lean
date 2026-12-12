# Achdou et al. behavior near the borrowing constraint

In the continuous-time income-fluctuation problem with an interest rate below the discount rate, low-income households hit the borrowing limit in finite time, their saving vanishes like a square root near it, and the stationary wealth distribution has a mass point there.

**Setting.** Income $z_t\in\{z_1,z_2\}$, $0<z_1<z_2$, switches from $z_j$ at Poisson rate $\lambda_j>0$. Wealth obeys $\dot a_t=z_t+ra_t-c_t$ with $a_t\ge\underline a$, where $r>0$ and $\underline a>-z_1/r$. Utility is $\mathbb{E}_0\int_0^\infty e^{-\rho t}u(c_t)\,dt$ with $\rho>r$ and $u$ strictly increasing, strictly concave, $C^2$ with $u''<0$, $u'(0^+)=\infty$. Let $c_j(a)$ be optimal consumption, $s_j(a)=z_j+ra-c_j(a)$ saving, and $\underline c_j=z_j+r\underline a>0$. Assume $c_2(\underline a)>c_1(\underline a)$ and set

$$
\nu_1=\frac{(\rho-r)\,u'(\underline c_1)+\lambda_1\big(u'(\underline c_1)-u'(c_2(\underline a))\big)}{-u''(\underline c_1)}>0 .
$$

**Theorem (Achdou, Han, Lasry, Lions and Moll 2022).**

1. As $a\downarrow\underline a$, $s_1(a)\sim-\sqrt{2\nu_1}\,\sqrt{a-\underline a}$.
2. A household with income $z_1$ starting at $a_0>\underline a$ reaches $\underline a$ in finite time if its income does not switch.
3. In the stationary distribution, the low-income wealth distribution has a Dirac mass at $\underline a$.

## Expansion

- Expand the Hamilton-Jacobi-Bellman equation for $v_1$ near $\underline a$, where the state constraint gives $c_1(\underline a)=\underline c_1$, to obtain $s_1(a)^2\approx2\nu_1(a-\underline a)$.
- Integrate $\dot a=s_1(a)$: since $\int da/\sqrt{a-\underline a}$ converges at $\underline a$, the hitting time is finite.
- In the Kolmogorov forward equation, finite-time arrival with zero outflow at $\underline a$ except by income switches forces a point mass there.

## Depends on

- [Bewley-Huggett-Aiyagari income-fluctuation problem](../../heterogeneous-agent-incomplete-markets/bewley-huggett-aiyagari-household-problem.md)

## Proof depends on

- [Bewley-Huggett-Aiyagari income-fluctuation problem](../../heterogeneous-agent-incomplete-markets/bewley-huggett-aiyagari-household-problem.md)
- [Stationary cross-sectional wealth distribution and aggregate asset supply](../../heterogeneous-agent-incomplete-markets/stationary-cross-sectional-wealth-distribution.md)

## Sources

Original paper: Yves Achdou, Jiequn Han, Jean-Michel Lasry, Pierre-Louis Lions and Benjamin Moll (2022), Income and wealth distribution in macroeconomics: a continuous-time approach, Review of Economic Studies 89(1), 45-86. Working-paper version of the same paper:

- [Achdou, Han, Lasry, Lions and Moll (2017), Income and Wealth Distribution in Macroeconomics: A Continuous-Time Approach, NBER working paper](https://doi.org/10.3386/w23732)
