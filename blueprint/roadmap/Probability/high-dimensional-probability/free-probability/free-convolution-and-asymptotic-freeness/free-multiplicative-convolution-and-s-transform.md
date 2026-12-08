# Free multiplicative convolution and Voiculescu's $S$-transform

For compactly supported probability measures $\mu, \nu$ on $[0, \infty)$ with positive means, the free multiplicative convolution $\mu \boxtimes \nu$ (the law of $a^{1/2} b a^{1/2}$ for free positive $a \sim \mu, b \sim \nu$) satisfies $S_{\mu \boxtimes \nu}(z) = S_\mu(z) S_\nu(z)$.

Let $\mu$ and $\nu$ be compactly supported Borel probability measures on $[0, \infty)$ with nonzero first moments $m_1(\mu) > 0$ and $m_1(\nu) > 0$. For each such $\mu$, let $\psi_\mu(z) = \sum_{n=1}^\infty m_n(\mu) z^n$ be the moment generating series $\int_{[0, \infty)} \frac{zx}{1 - zx}\, d\mu(x)$, invertible near $0$ since $\psi_\mu'(0) = m_1(\mu) > 0$, and set Voiculescu's $S$-transform near $0$ to be

$$
S_\mu(z) := \frac{1 + z}{z}\, \psi_\mu^{\langle -1 \rangle}(z).
$$

If $a, b \ge 0$ are freely independent positive elements in a $C^*$-probability space with laws $\mu, \nu$, then the distribution of the positive self-adjoint element $a^{1/2} b a^{1/2}$ depends only on $\mu$ and $\nu$ (giving the free multiplicative convolution $\mu \boxtimes \nu$), has positive mean $m_1(\mu) m_1(\nu)$, and satisfies

$$
S_{\mu \boxtimes \nu}(z) = S_\mu(z)\, S_\nu(z)
$$

on a common neighborhood of $0$.

## Depends on

- [Free independence](../is-freely-independent.md)
- [$C^*$-probability space](c-star-probability-space-and-analytic-r-transform.md)
- [Spectral distribution of a self-adjoint element](spectral-distribution-of-a-self-adjoint-element.md)

## Proof depends on

- [Free independence](../is-freely-independent.md)
- [Free cumulants of a moment sequence](../free-cumulant.md)
- [$C^*$-probability space](c-star-probability-space-and-analytic-r-transform.md)
- [Spectral distribution of a self-adjoint element](spectral-distribution-of-a-self-adjoint-element.md)
- [Voiculescu's analytic $R$-transform](analytic-r-transform.md)

## Sources

- D. Voiculescu, *Multiplication of certain non-commuting random variables*, J. Operator Theory 18 (1987), 223–235.
- A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*, London Mathematical Society Lecture Note Series 335, Cambridge University Press (2006), [Cambridge University Press](https://doi.org/10.1017/CBO9780511735127), Lecture 18, Theorem 18.14 (pp. 295–302).
