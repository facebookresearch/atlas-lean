# Existence and moment bounds for a single-name default intensity

Let $W^*$ be a standard Brownian motion with respect to a filtration $(\mathcal{G}_t)_{t\ge0}$, and let $V$ be an independent standard Brownian motion adapted to this filtration. Let $X$ be the systematic factor

$$
dX_t = -\gamma X_t\,dt + dV_t, \qquad X_0 = 0, \qquad \gamma > 0.
$$

Let $\xi$ be a $(\mathcal{G}_t)$-adapted point process taking values in $[0,1]$, with $\xi_0=0$. Fix a type $p=(\alpha,\bar\lambda,\sigma,\beta^C,\beta^S)\in[0,\infty)^4\times\mathbb{R}$ and an initial intensity $\lambda_\circ\in[0,\infty)$. Consider the real-valued single-name equation

$$
d\lambda_t = -\alpha(\lambda_t-\bar\lambda)\,dt + \sigma\sqrt{\lambda_t\vee0}\,dW^*_t + \beta^C\,d\xi_t + \beta^S\lambda_t\,dX_t, \qquad t>0, \qquad \lambda_0=\lambda_\circ.
$$

Here $a\vee b=\max\{a,b\}$.

**Lemma.** There is a nonnegative solution $\lambda$ of this equation. Moreover,

$$
\sup_{t\in[0,T]}\mathbb{E}[|\lambda_t|^q]<\infty
$$

for every $T>0$ and every real $q\ge1$, where $\mathbb{E}$ denotes expectation.

## Depends on

- [Self-exciting default intensities in a large portfolio](self-exciting-default-intensities-in-a-large-portfolio.md): the systematic factor and firm types.

## Proof depends on

- Section 10 of the source: the exponential change of variables removing the linear drift and the factor term, and approximations frozen on the grid $\lfloor tk\rfloor/k$ for positive integers $k$.
- Section 10 of the source: the stochastic-integral moment inequality used to obtain uniform moment bounds for the approximations.
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md): the moment bounds in Section 10.
- Section 10 of the source: the Yamada–Watanabe estimate used to show that the approximations form a Cauchy sequence in $L^1$.

## Expansion

- State the exponential change of variables and the frozen-grid approximation result used in Section 10 as separate prerequisites.
- State the stochastic-integral moment inequality used for the uniform moment bounds in Section 10. The source uses this inequality without stating a separate lemma for it.
- State the Yamada–Watanabe estimate used for the $L^1$ Cauchy argument in Section 10. The source uses this estimate without stating a separate lemma for it.

## Sources

- K. Giesecke, K. Spiliopoulos and R. B. Sowers, “Default clustering in large portfolios: typical events”, *The Annals of Applied Probability* 23(1) (2013), 348–385, <https://doi.org/10.1214/12-AAP845>; the publisher's electronic reprint: <https://arxiv.org/abs/1104.1773v3>: Section 2 (the independence of the Brownian motion driving the systematic factor from the idiosyncratic Brownian motions, and the systematic factor (2.4)), Section 3 (equation (3.1) and Lemma 3.1), and Section 10 (proof of Lemma 3.1).
