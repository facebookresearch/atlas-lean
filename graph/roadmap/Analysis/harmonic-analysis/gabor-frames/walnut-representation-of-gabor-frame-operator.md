# Walnut representation of the Gabor frame operator

For separable lattices $\alpha \mathbb{Z}^d \times \beta \mathbb{Z}^d$ and well-localized windows, Poisson summation in the modulation index converts the Gabor frame operator into Walnut's unconditionally convergent series of weighted spatial translations, yielding the painless nonorthogonal expansion criterion.

Let $d \ge 1$, let $\alpha, \beta > 0$, and let $g, \gamma \in S_0(\mathbb{R}^d)$ (or more generally in the Wiener amalgam space $W(L^\infty, \ell^1)(\mathbb{R}^d) = \{h \in L^\infty(\mathbb{R}^d) : \sum_{k \in \mathbb{Z}^d} \operatorname{ess\,sup}_{x \in [0, 1]^d} |h(x + k)| < \infty\}$). For each $n \in \mathbb{Z}^d$, define the $\alpha \mathbb{Z}^d$-periodic correlation function

$$
G_n(x) = \sum_{k \in \mathbb{Z}^d} \overline{g(x - \alpha k - n / \beta)}\,\gamma(x - \alpha k), \qquad \text{for almost every } x \in \mathbb{R}^d.
$$

Then the correlation bounds satisfy $\sum_{n \in \mathbb{Z}^d} \|G_n\|_{L^\infty} < \infty$, and for every $f \in L^2(\mathbb{R}^d)$, the mixed Gabor frame operator admits the **Walnut representation**

$$
S_{g, \gamma, \alpha, \beta} f = \beta^{-d} \sum_{n \in \mathbb{Z}^d} G_n \cdot T_{n / \beta} f,
$$

with unconditional convergence in $L^2(\mathbb{R}^d)$ (and absolute convergence in operator norm).

As an immediate corollary (Daubechies–Grossmann–Meyer painless nonorthogonal expansions): for the ordinary frame operator, set $\gamma = g$. If $g \in L^\infty(\mathbb{R}^d)$ is supported in $[0, 1/\beta]^d$, then $G_n = 0$ almost everywhere for every $n \ne 0$, so $S_{g, \alpha, \beta} f = \beta^{-d} G_0 \cdot f$ is a multiplication operator and $\mathcal{G}(g, \alpha, \beta)$ is a frame for $L^2(\mathbb{R}^d)$ with bounds $A, B > 0$ if and only if $\beta^d A \le \sum_{k \in \mathbb{Z}^d} |g(x - \alpha k)|^2 \le \beta^d B$ for almost every $x \in \mathbb{R}^d$.

## Depends on

- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)
- [Feichtinger algebra](../modulation-spaces-and-uncertainty/feichtinger-algebra.md)
- [Minimality and Poisson summation in Feichtinger's algebra](../modulation-spaces-and-uncertainty/feichtinger-algebra-minimality-and-poisson-summation.md)

## Proof depends on

- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)
- [Minimality and Poisson summation in Feichtinger's algebra](../modulation-spaces-and-uncertainty/feichtinger-algebra-minimality-and-poisson-summation.md)
- [Parseval's identity on the circle](../fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 6, §6.3–§6.4, Theorems 6.3.2 and 6.4.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- I. Daubechies, *The wavelet transform, time-frequency localization and signal analysis*, IEEE Trans. Inform. Theory 36 (1990), 961–1005, §3, [doi:10.1109/18.57199](https://doi.org/10.1109/18.57199).
- R. Balan, J. G. Christensen, I. A. Krishtal, K. A. Okoudjou and J. L. Romero, *Multi-window Gabor frames in amalgam spaces*, §2.2, Theorem 3, equations (14)–(16), p. 7, [arXiv:1108.6108v2](https://arxiv.org/abs/1108.6108v2).
