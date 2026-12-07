# Maximum-entropy lower bound and non-quadratic contrast approximation for negentropy

Matching expectations of non-quadratic test functions against a standard Gaussian yields a rigorous exponential-family lower bound on scalar negentropy, whose leading quadratic expansion motivates robust non-polynomial ICA contrasts.

**Theorem (Hyvärinen 1998).** Let $Y$ be a real-valued random variable with Lebesgue density $p$, zero mean, unit variance, and finite differential entropy $h(Y)$. Let $G_1, \dots, G_m : \mathbb{R} \to \mathbb{R}$ be measurable functions with finite expectations $c_k = \mathbb{E}[G_k(Y)]$. Suppose there exist real multipliers $\alpha_0, \alpha_1, \alpha_2, \beta_1, \dots, \beta_m$ such that the exponential-family density

$$
p^*(y) = \exp\!\left(\alpha_0 + \alpha_1 y + \alpha_2 y^2 + \sum_{k=1}^m \beta_k G_k(y)\right)
$$

integrates to $1$ and satisfies the moment constraints $\int y\,p^*(y)\,dy = 0$, $\int y^2\,p^*(y)\,dy = 1$, and $\int G_k(y)\,p^*(y)\,dy = c_k$ for $k = 1, \dots, m$, with $\log p^* \in L^1(p)$. Let $\phi$ be the standard normal density. Then:

1. **Exact lower bound:** $h(p) \le h(p^*)$, and hence

$$
J(Y) = h(\phi) - h(p) \ge h(\phi) - h(p^*) = D_{\mathrm{KL}}(p^* \| \phi) \ge 0.
$$

2. **Small-deviation quadratic expansion:** If the test functions are orthonormalized in $L^2(\phi)$ against $\{1, y, y^2\}$ (so $\mathbb{E}[G_k(\nu)] = \mathbb{E}[\nu G_k(\nu)] = \mathbb{E}[\nu^2 G_k(\nu)] = 0$ and $\mathbb{E}[G_j(\nu) G_k(\nu)] = \delta_{jk}$ for $\nu \sim \mathcal{N}(0, 1)$) and the moment generating function of $(y, y^2, G_1(y), \dots, G_m(y))$ is finite on an open neighborhood of $(0, 0, 0)$ under $\phi$, then as $c \to 0$,

$$
D_{\mathrm{KL}}(p^* \| \phi) = \frac{1}{2}\sum_{k=1}^m c_k^2 + O(\|c\|_2^3).
$$

**Proof sketch.** Because $p$ and $p^*$ share the moments of $1, y, y^2, G_1, \dots, G_m$, $-\int p \log p^* = -\int p^* \log p^* = h(p^*)$, so $h(p^*) - h(p) = D_{\mathrm{KL}}(p \| p^*) \ge 0$. For part 2, the Fisher information matrix of the natural exponential family at $\beta = 0$ restricts to $I_m$ on the $L^2(\phi)$-orthogonal directions $G_1, \dots, G_m$, giving $\beta_k = c_k + O(\|c\|_2^2)$ and $D_{\mathrm{KL}}(p^* \| \phi) = \frac{1}{2}\|c\|_2^2 + O(\|c\|_2^3)$.

## Depends on

- [Negentropy of a continuous random vector](negentropy.md)

## Proof depends on

- [Negentropy of a continuous random vector](negentropy.md)
- [Nonnegativity and invertible affine invariance of negentropy](negentropy-nonnegativity-and-affine-invariance.md)

## Sources

- A. Hyvärinen, "New approximations of differential entropy for independent component analysis and projection pursuit", *Advances in Neural Information Processing Systems* 10 (1998), 273–279.
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Section 5.6, Equations (5.30)–(5.36), [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, Theorem 12.1.1, [doi:10.1002/047174882X](https://doi.org/10.1002/047174882X).
