# Uniform convergence of the complex geometric series on closed subdiscs

Fix a real $\rho$ with $0\le\rho<1$. The polynomials $S_n(z)=\sum_{j=0}^n z^j$ converge uniformly to $1/(1-z)$ on the closed disc $|z|\le\rho$. Explicitly, for every $\varepsilon>0$ there is an integer $N\ge0$ such that

$$
\left|S_n(z)-\frac{1}{1-z}\right|<\varepsilon
\qquad\text{for all }n\ge N\text{ and all }z\in\mathbb C\text{ with }|z|\le\rho.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the partial sum has coefficients in $\mathbb C$ and includes the term of degree $n$.
- [Closed Disc](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem7040/closed-disc.md)
- [Extended supremum norm on a set](../uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): the same error bound applies throughout the disc.

## Proof depends on

- [Tail of a geometric series](has-sum-geometric-tail-of-norm-lt-one.md): starting at index zero gives the pointwise sum $1/(1-z)$ on $|z|<1$.
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](geometric-series-convergence.md): the nonnegative real series with ratio $\rho$ supplies the majorant.
- [Weierstrass M-test: normal convergence implies uniform convergence](../uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): apply the majorant $\rho^j$ to the terms $z^j$.

## Sources

- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html), online text (copyright 1999, 2001), [chapter 8, §8.3](https://cain.math.gatech.edu/winter99/ch8.pdf#page=5), printed pp. 8.5–8.6: the finite geometric-sum identity, its pointwise limit, and the uniform convergence claim across the page break. The definition of uniform convergence is in §8.1, p. 8.1; the M-test is in §8.2, pp. 8.3–8.4.
