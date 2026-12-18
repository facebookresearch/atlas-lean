# Coefficient expansion for a multiplier built from leading gaps

**Lemma (Melman, §2, Theorem 2.1, equation (1), scalar case).** Let $p\in\mathbb C[z]$ have three largest exponents with nonzero coefficients $n$, $n-k$, and $n-k-\ell$, where $k,\ell$ are positive integers. Write

$$p(z)=az^n+bz^{n-k}+cz^{n-k-\ell}+T(z),$$

where $a,b,c$ are the corresponding nonzero coefficients and $T$ consists of the terms below degree $n-k-\ell$. In particular, $T=0$ if $p$ has exactly three nonzero terms. For every positive integer $m$ and every $M\in\mathbb C$,

$$\begin{aligned}
(az^{k+m}-bz^m-M)p(z)
={}&a^2z^{n+k+m}+ac z^{n-\ell+m}-b^2z^{n-k+m}-Ma z^n\\
&+az^{k+m}T(z)-bz^m\bigl(cz^{n-k-\ell}+T(z)\bigr)\\
&-M\bigl(bz^{n-k}+cz^{n-k-\ell}+T(z)\bigr).
\end{aligned}$$

The contributions $abz^{n+m}$ and $-baz^{n+m}$ cancel when the product is expanded.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for polynomial multiplication and coefficients.

## Sources

- A. Melman, [*Improved Cauchy radius for scalar and matrix polynomials*](https://doi.org/10.1090/proc/13826), *Proceedings of the American Mathematical Society* **146** (2018), no. 2, 613–624. [arXiv:1709.03040v1](https://arxiv.org/pdf/1709.03040v1), §2, proof of Theorem 2.1, equation (1), p. 3; scalar specialization in §3, proof of Theorem 3.1(1), p. 9.
