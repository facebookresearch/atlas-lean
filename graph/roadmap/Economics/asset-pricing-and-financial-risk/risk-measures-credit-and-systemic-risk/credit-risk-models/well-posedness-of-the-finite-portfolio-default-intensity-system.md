# Well-posedness of the finite-portfolio default intensity system

For every positive integer $N$, consider the intensity system of [self-exciting default intensities in a large portfolio](self-exciting-default-intensities-in-a-large-portfolio.md), with firm types $p^{N,n}=(\alpha^{N,n},\bar\lambda^{N,n},\sigma^{N,n},\beta^C_{N,n},\beta^S_{N,n})\in[0,\infty)^4\times\mathbb{R}$, initial intensities $\lambda^{N,n}_\circ\ge0$ for $n=1,\ldots,N$, and systematic loading $\varepsilon_N>0$. Use the Brownian motions, independent exponential default thresholds, systematic factor with $X_0=0$ and $\gamma>0$, default times and default rate $L^N$ defined on that page.

The intensity equations are

$$
d\lambda^{N,n}_t = -\alpha^{N,n}(\lambda^{N,n}_t-\bar\lambda^{N,n})\,dt + \sigma^{N,n}\sqrt{\lambda^{N,n}_t}\,dW^n_t + \beta^C_{N,n}\,dL^N_t + \varepsilon_N\beta^S_{N,n}\lambda^{N,n}_t\,dX_t, \qquad \lambda^{N,n}_0=\lambda^{N,n}_\circ.
$$

**Theorem.** For every positive integer $N$, this system has a unique solution such that

$$
\lambda^{N,n}_t\ge0 \qquad \text{for every } n\in\{1,\ldots,N\} \text{ and } t\ge0.
$$

## Depends on

- [Self-exciting default intensities in a large portfolio](self-exciting-default-intensities-in-a-large-portfolio.md): the intensity system, its parameters and drivers, the default times and the default rate.

## Proof depends on

- [Existence and moment bounds for a single-name default intensity](existence-and-moment-bounds-for-a-single-name-default-intensity.md): Lemma 3.1, applied with $\varepsilon_N\beta^S_{N,n}$ in place of $\beta^S$.
- [Uniqueness of a single-name default intensity](uniqueness-of-a-single-name-default-intensity.md): Lemma 3.2.
- The construction between successive default times in the proof of Proposition 3.3 of the source: $L^N$ is constant between defaults, each default raises the intensity of firm $n$ by $\beta^C_{N,n}/N$, and the pool has at most $N$ defaults.

## Expansion

- State the construction between successive default times in the proof of Proposition 3.3, summarized under Proof depends on, as a separate result.
- Resolve the proof prerequisites of [Existence and moment bounds for a single-name default intensity](existence-and-moment-bounds-for-a-single-name-default-intensity.md) and [Uniqueness of a single-name default intensity](uniqueness-of-a-single-name-default-intensity.md).

## Sources

- K. Giesecke, K. Spiliopoulos and R. B. Sowers, “Default clustering in large portfolios: typical events”, *The Annals of Applied Probability* 23(1) (2013), 348–385, <https://doi.org/10.1214/12-AAP845>; the publisher's electronic reprint: <https://arxiv.org/abs/1104.1773v3>: Section 2 (the intensity system (2.1), default times and default rate (2.2)–(2.3), and systematic factor (2.4)), and Section 3 (Proposition 3.3 and its proof).
