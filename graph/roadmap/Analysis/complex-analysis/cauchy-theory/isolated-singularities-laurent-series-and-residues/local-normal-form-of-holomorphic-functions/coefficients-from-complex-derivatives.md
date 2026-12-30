# Recovering complex power series coefficients from derivatives

Let $p\in\mathbb C$, let $0<R\le\infty$, and put $D=\{z\in\mathbb C:|z-p|<R\}$, the whole plane if $R=\infty$. Suppose $f:D\to\mathbb C$ and complex numbers $c_0,c_1,\ldots$ satisfy

$$
f(z)=\lim_{N\to\infty}\sum_{n=0}^N c_n(z-p)^n \qquad (z\in D).
$$

Then $f$ has complex derivatives of every order throughout $D$. With $f^{(0)}=f$ and $f^{(n+1)}=(f^{(n)})'$, the coefficients are

$$
c_n=\frac{f^{(n)}(p)}{n!}\qquad(n=0,1,2,\ldots).
$$

## Depends on

- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): the disc for finite $R$.
- [An ordered complex series in real coordinates](../../../../sequences-and-series/coordinate-tests-for-complex-convergence/an-ordered-complex-series-in-real-coordinates.md): the partial-sum convention.
- [Complex derivative at a point](../../cauchy-riemann-equations/complex-derivative.md)

## Proof depends on

- [Termwise differentiation of a complex power series on a disc](termwise-differentiation-on-a-disc.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, ed. 1.6 (August 2025), §7.4, Theorem 7.4.3 and Definition 7.4.4, pp. 111–112 (disc of convergence); §8.1, Theorem 8.1.2, p. 121, and the paragraph before Corollary 8.1.5, the corollary and its proof, p. 122 (repeated differentiation and the coefficient formula) (not read; unverified).
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), v1.10 (5 November 2026), §2.4.2, Corollary 2.4.3, p. 47 (statement on a disc; Exercise 2.4.4 leaves the proof details to the reader).
