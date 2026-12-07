# $\alpha$-stable Lévy processes and self-similarity

For stability index $\alpha \in (0, 2]$, an $\alpha$-stable real Lévy process is defined as a Lévy process obeying $(X_{ct}) \stackrel{d}{=} (c^{1/\alpha} X_t + t d(c))$ for all $c > 0$ (with $d(c) = 0$ in the strictly stable case).

Fix $\alpha \in (0, 2]$. A real-valued Lévy process $X = (X_t)_{t \ge 0}$ is **$\alpha$-stable** (respectively, **strictly $\alpha$-stable**) if for every $c > 0$ there exists $d(c) \in \mathbb{R}$ (respectively, $d(c) = 0$) such that

$$
(X_{ct})_{t \ge 0} \stackrel{d}{=} \bigl(c^{1/\alpha} X_t + t\, d(c)\bigr)_{t \ge 0}.
$$

For $\alpha = 2$, $X$ is Brownian motion (with drift in the non-strict case). For $\alpha \in (0, 2)$, $X$ is purely non-Gaussian ($A = 0$) with Lévy measure

$$
\nu(dx) = \bigl(c_+ x^{-1 - \alpha} \mathbf{1}_{(0, \infty)}(x) + c_- |x|^{-1 - \alpha} \mathbf{1}_{(-\infty, 0)}(x)\bigr)\, dx,
$$

where $c_+, c_- \ge 0$ with $c_+ + c_- > 0$, skewness parameter $\beta = (c_+ - c_-)/(c_+ + c_-) \in [-1, 1]$, scale parameter $\sigma > 0$, location parameter $\gamma \in \mathbb{R}$, and characteristic exponent

$$
\Psi(\xi) = \begin{cases} \sigma^\alpha |\xi|^\alpha \bigl(1 - i \beta \operatorname{sgn}(\xi) \tan(\pi \alpha / 2)\bigr) - i \gamma \xi & \text{if } \alpha \ne 1, \\ \sigma |\xi| \bigl(1 + i \beta \frac{2}{\pi} \operatorname{sgn}(\xi) \log |\xi|\bigr) - i \gamma \xi & \text{if } \alpha = 1. \end{cases}
$$

Strict $\alpha$-stability ($d(c) = 0$) holds if and only if $\gamma = 0$ when $\alpha \ne 1$, and $\beta = 0$ when $\alpha = 1$. When $\alpha \in (0, 1)$, $c_- = 0$, and $X$ is strictly stable (zero drift), $X$ is an $\alpha$-stable subordinator with $\Phi(\lambda) = c_0 \lambda^\alpha$ for $c_0 = c_+ \Gamma(1 - \alpha) / \alpha > 0$.

## Depends on

- [Stable distribution of a given index](../stable-distributions-and-domains-of-attraction/is-stable.md)
- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet](levy-khintchine-uniqueness-and-multivariate.md)
- [Subordinators and the Lévy–Khintchine Laplace exponent](subordinators-and-laplace-exponent.md)

## Proof depends on

- [Stable distribution of a given index](../stable-distributions-and-domains-of-attraction/is-stable.md)
- [Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet](levy-khintchine-uniqueness-and-multivariate.md)
- [Subordinators and the Lévy–Khintchine Laplace exponent](subordinators-and-laplace-exponent.md)

## Sources

- K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), [Cambridge University Press](https://www.cambridge.org/9780521553025), Chapter 3, Theorem 14.3 and Section 14 (pp. 76–88).
- J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press (1996), [Cambridge University Press](https://www.cambridge.org/9780521646321), Chapter VIII, Section 1 (pp. 216–220).
