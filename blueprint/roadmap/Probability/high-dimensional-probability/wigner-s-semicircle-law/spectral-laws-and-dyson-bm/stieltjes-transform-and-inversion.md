# Stieltjes transform, Stieltjes–Perron inversion, and weak-convergence criterion

The Stieltjes transform of a probability measure $\mu$ on $\mathbb{R}$ is defined on the upper half-plane $\mathbb{C}_+$ by $m_\mu(z) = \int_{\mathbb{R}} (x - z)^{-1}\,d\mu(x)$.

For a probability measure $\mu$ on $\mathbb{R}$, its **Stieltjes transform** is the holomorphic function on the open upper half-plane $\mathbb{C}_+ = \{z \in \mathbb{C} : \operatorname{Im} z > 0\}$ defined by

$$
m_\mu(z) := \int_{\mathbb{R}} \frac{1}{x - z}\, d\mu(x), \qquad z \in \mathbb{C}_+.
$$

It satisfies $\operatorname{Im} m_\mu(z) > 0$, $|m_\mu(z)| \le (\operatorname{Im} z)^{-1}$, and $\lim_{y \to \infty} (-i y)\, m_\mu(iy) = 1$. For any real continuity points $a < b$ of $\mu$, the **Stieltjes–Perron inversion formula** recovers $\mu((a, b])$ via

$$
\mu((a, b]) = \lim_{\varepsilon \downarrow 0} \frac{1}{\pi} \int_a^b \operatorname{Im} m_\mu(x + i\varepsilon)\, dx.
$$

Furthermore, a sequence of probability measures $(\mu_n)$ on $\mathbb{R}$ converges weakly to a probability measure $\mu$ if and only if $m_{\mu_n}(z) \to m_\mu(z)$ for every $z \in \mathbb{C}_+$ (equivalently, on a set with an accumulation point in $\mathbb{C}_+$).

## Depends on

- [Semicircle distribution defined by its density](../semicircle-real.md)

## Proof depends on

- [Semicircle distribution defined by its density](../semicircle-real.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 2, Section 2.4, Theorem 2.4.3 and Theorem 2.4.4 (pp. 61–63).
- Z. Bai and J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed., Springer Series in Statistics, Springer (2010), [Springer](https://link.springer.com/book/10.1007/978-1-4419-0661-8), Appendix B, Theorem B.8 and Theorem B.9.
