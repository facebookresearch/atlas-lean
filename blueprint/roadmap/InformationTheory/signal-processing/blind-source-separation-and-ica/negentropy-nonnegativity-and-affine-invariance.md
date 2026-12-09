# Nonnegativity and invertible affine invariance of negentropy

Negentropy equals the Kullback–Leibler divergence to the covariance-matched Gaussian law, is strictly positive for every non-Gaussian distribution, and is invariant under all invertible affine transformations.

**Theorem.** Let $X$ be an $\mathbb{R}^d$-valued random vector with Lebesgue density $p_X$, positive-definite covariance $\Sigma \succ 0$, and finite differential entropy $h(X) \in (-\infty, \infty)$, and let $p_G$ denote the density of $X_{\mathrm{gauss}} \sim \mathcal{N}(\mathbb{E}[X], \Sigma)$. Then:

1. **KL representation and nonnegativity:**

$$
J(X) = D_{\mathrm{KL}}(p_X \| p_G) = \int_{\mathbb{R}^d} p_X(x) \log\frac{p_X(x)}{p_G(x)}\,dx \ge 0,
$$

with $J(X) = 0$ if and only if $p_X = p_G$ almost everywhere (i.e. $X$ is Gaussian).

2. **Invertible affine invariance:** For every invertible matrix $A \in \mathrm{GL}(d, \mathbb{R})$ and every shift $b \in \mathbb{R}^d$,

$$
J(A X + b) = J(X).
$$

**Proof sketch.** Because $\log p_G(x)$ is a quadratic polynomial in $x - \mathbb{E}[X]$ and $p_X$ shares the first two moments of $p_G$, $-\int p_X \log p_G = -\int p_G \log p_G = h(X_{\mathrm{gauss}})$. Subtracting $h(X) = -\int p_X \log p_X$ gives $J(X) = D_{\mathrm{KL}}(p_X \| p_G) \ge 0$ by Gibbs' inequality, with equality iff $p_X = p_G$ a.e. Under $Y = A X + b$, the change-of-variables formula yields $h(Y) = h(X) + \log|\det A|$ while $\det(\operatorname{Cov}(Y)) = (\det A)^2 \det \Sigma$ yields $h(Y_{\mathrm{gauss}}) = h(X_{\mathrm{gauss}}) + \log|\det A|$; the two $\log|\det A|$ terms cancel in $J(Y) = h(Y_{\mathrm{gauss}}) - h(Y) = J(X)$.

## Depends on

- [Negentropy of a continuous random vector](negentropy.md)

## Proof depends on

- [Negentropy of a continuous random vector](negentropy.md)
- [Differential entropy and Gaussian maximum entropy](../../channel-coding/differential-entropy-and-gaussian-maximum-entropy.md)

## Sources

- P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994), 287–314, Section 2.3, Equation (2.13), and Appendix A.2, [doi:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9).
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, Theorem 8.6.5, [doi:10.1002/047174882X](https://doi.org/10.1002/047174882X).
