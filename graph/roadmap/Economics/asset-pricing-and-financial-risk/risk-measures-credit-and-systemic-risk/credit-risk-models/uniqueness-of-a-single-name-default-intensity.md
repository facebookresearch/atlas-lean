# Uniqueness of a single-name default intensity

Let $W^*$ be a standard Brownian motion with respect to a filtration $(\mathcal{G}_t)_{t\ge0}$, and let $V$ be an independent standard Brownian motion adapted to this filtration. Let $X$ be the systematic factor

$$
dX_t = -\gamma X_t\,dt + dV_t, \qquad X_0 = 0, \qquad \gamma > 0.
$$

Let $\xi$ be a $(\mathcal{G}_t)$-adapted point process taking values in $[0,1]$, with $\xi_0=0$. Fix a type $p=(\alpha,\bar\lambda,\sigma,\beta^C,\beta^S)\in[0,\infty)^4\times\mathbb{R}$ and an initial intensity $\lambda_\circ\in[0,\infty)$. Consider the real-valued single-name equation

$$
d\lambda_t = -\alpha(\lambda_t-\bar\lambda)\,dt + \sigma\sqrt{\lambda_t\vee0}\,dW^*_t + \beta^C\,d\xi_t + \beta^S\lambda_t\,dX_t, \qquad t>0, \qquad \lambda_0=\lambda_\circ.
$$

Here $a\vee b=\max\{a,b\}$.

**Lemma.** The solution of this equation is unique.

## Depends on

- [Self-exciting default intensities in a large portfolio](self-exciting-default-intensities-in-a-large-portfolio.md): the systematic factor and firm types.
- [Existence and moment bounds for a single-name default intensity](existence-and-moment-bounds-for-a-single-name-default-intensity.md): existence of a solution.

## Proof depends on

- Section 10 of the source: the Yamada–Watanabe argument for the diffusion coefficient $\sqrt{\lambda\vee0}$, which is Hölder continuous of order $1/2$, together with the Lipschitz factor term.

## Expansion

- State the Yamada–Watanabe estimate used for uniqueness in Section 10 as a separate prerequisite, including the treatment of the Lipschitz factor term. The source uses this estimate without stating a separate lemma for it.
- Resolve the proof prerequisites of [Existence and moment bounds for a single-name default intensity](existence-and-moment-bounds-for-a-single-name-default-intensity.md).

## Sources

- K. Giesecke, K. Spiliopoulos and R. B. Sowers, “Default clustering in large portfolios: typical events”, *The Annals of Applied Probability* 23(1) (2013), 348–385, <https://doi.org/10.1214/12-AAP845>; the publisher's electronic reprint: <https://arxiv.org/abs/1104.1773v3>: Section 2 (the independence of the Brownian motion driving the systematic factor from the idiosyncratic Brownian motions, and the systematic factor (2.4)), Section 3 (equation (3.1) and Lemma 3.2), and Section 10 (the uniqueness argument).
