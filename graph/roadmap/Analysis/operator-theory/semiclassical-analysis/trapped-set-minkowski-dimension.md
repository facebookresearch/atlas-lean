# Upper Minkowski dimension of a semiclassical trapped set

**Definition (Sjöstrand–Zworski, §8, arXiv:math/0506307v1, pp. 62–63, following (8.11)).** Let $p(x,\xi)=|\xi|^2+V(x)$ on $T^*\mathbb{R}^n$, where $V$ is smooth, real-valued, and compactly supported. Let $E>0$ be a regular value of $p$, so that $dp$ does not vanish on the energy surface $\Sigma_E=p^{-1}(E)$. Suppose the set $K_E$ of points in $\Sigma_E$ whose Hamilton trajectories stay bounded for all positive and negative times is nonempty and compact. Fix a smooth Riemannian metric on $\Sigma_E$, and let $T_E(\varepsilon)$ be the volume in that surface of the points at distance less than $\varepsilon$ from $K_E$.

The **upper Minkowski dimension** of $K_E$ in $\Sigma_E$ is

$$
m_0=2n-1-\sup\left\{\alpha\in\mathbb{R}:\limsup_{\varepsilon\downarrow0}\varepsilon^{-\alpha}T_E(\varepsilon)<\infty\right\}.
$$

For every $m>m_0$, there is a constant $C_m$ such that $T_E(\varepsilon)\le C_m\varepsilon^{2n-1-m}$ for sufficiently small $\varepsilon$. The set is **of pure dimension** in the sense of Sjöstrand–Zworski if the same upper bound holds at $m=m_0$. This endpoint condition is the one used after (8.11) to take the rank exponent to be $(m_0-1)/2$ rather than a strictly larger number.

## Sources

- Johannes Sjöstrand and Maciej Zworski, "Fractal upper bounds on the density of semiclassical resonances", *Duke Mathematical Journal* **137** (2007), 381–459, [DOI: 10.1215/s0012-7094-07-13731-1](https://doi.org/10.1215/s0012-7094-07-13731-1), §8, [arXiv:math/0506307v1](https://arxiv.org/pdf/math/0506307v1), pp. 62–63, (8.11) and the tube-volume discussion immediately following it.
