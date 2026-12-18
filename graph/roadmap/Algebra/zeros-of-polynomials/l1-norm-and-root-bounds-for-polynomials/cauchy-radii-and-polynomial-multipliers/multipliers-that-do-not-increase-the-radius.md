# Polynomial multipliers that do not increase the Cauchy radius

Let $p(z)=\sum_{j=0}^{n} a_jz^j\in\mathbb C[z]$ have degree $n$ and at least three nonzero coefficients. Denote the three largest exponents with nonzero coefficients, in decreasing order, by $n,\ n-k,\ n-k-\ell$. Thus $k$ and $\ell$ are the successive positive gaps. Put $a=a_n$, $b=a_{n-k}$ and $c=a_{n-k-\ell}$, and form

$$\begin{aligned}
 q_1(z)&=(az^{k+\ell}-bz^\ell-c)\,p(z),\\
 q_2(z)&=(az^{2k}-bz^k+b^2/a)\,p(z).
\end{aligned}$$

Their Cauchy radii satisfy $\rho(q_1)\leq\rho(p)$ and $\rho(q_2)\leq\rho(p)$. If $\ell=k$, also put

$$q_3(z)=(az^{2k}-bz^k-c+b^2/a)\,p(z).$$

Then $\rho(q_3)\leq\rho(p)$. All coefficients inside the multipliers are used as complex numbers; in particular $b^2$ is the square of $b$, not its squared modulus.

## Depends on

- [Cauchy radius of a scalar polynomial](scalar-cauchy-radius.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for the coefficients and the exponents on which they are nonzero.

## Proof depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for coefficient convolution when multiplying polynomials.
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md), for the absolute values used in the coefficient estimates.
- Melman obtains the scalar comparison from the one-by-one case of Theorem 2.1: use the absolute value norm and the coefficient triangle inequalities from its proof (arXiv v1, §2).

## Expansion

Specialize the multiplier comparison of Theorem 2.1 to scalar coefficients as in the proof of Theorem 3.1(1) (arXiv v1, p. 9).

## Sources

- A. Melman, [*Improved Cauchy radius for scalar and matrix polynomials*](https://doi.org/10.1090/proc/13826), *Proceedings of the American Mathematical Society* **146** (2018), no. 2, 613–624. Locator in the author’s [arXiv:1709.03040v1](https://arxiv.org/pdf/1709.03040v1): §3, Theorem 3.1(1), p. 9.
