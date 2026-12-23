# Termwise differentiation of a complex power series on a disc

Fix $p\in\mathbb C$, a radius $0<R\le\infty$ and a sequence $(c_n)_{n\ge 0}$ of complex numbers. Write $D=\{z\in\mathbb C:|z-p|<R\}$, with $D=\mathbb C$ if $R=\infty$. Suppose the series

$$
f(z)=\sum_{n=0}^{\infty} c_n(z-p)^n
$$

converges at every $z\in D$. Then $f:D\to\mathbb C$ is complex differentiable throughout $D$. The differentiated series converges on the same disc and satisfies

$$
f'(z)=\sum_{n=1}^{\infty} n c_n(z-p)^{n-1}.
$$

Both sums are limits of partial sums in increasing order of $n$.

## Depends on

- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): the disc for finite $R$.
- [An ordered complex series in real coordinates](../../../../sequences-and-series/coordinate-tests-for-complex-convergence/an-ordered-complex-series-in-real-coordinates.md): the partial-sum convention.
- [Complex derivative at a point](../../cauchy-riemann-equations/complex-derivative.md)

## Proof depends on

- [Boundedness of a convergent sequence](../../../../sequences-and-series/limits-of-real-sequences/convergent-bounded.md): the partial sums at $p+r$ for $0<r<R$.
- [Cauchy's root test, absolute convergence case](../../../../sequences-and-series/convergence/convergence-tests/root-test/summable-norm-of-root-test-tendsto-lt-on.md): for the majorant $Mn(s/r)^{n-1}$, where $0<s<r<R$ and $M>0$ bounds $|c_n|r^{n-1}$ for $n\ge 1$.
- [The Weierstrass bound for an indexed family](../../../../sequences-and-series/convergence/uniform-convergence/uniform-convergence-from-a-summable-majorant/the-weierstrass-bound-for-an-indexed-family.md): uniform convergence of the difference-quotient series on the smaller disc.
- [Continuous evaluation of a polynomial](../../../../../Topology/topological-rings-fields/continuity-of-polynomial-evaluation/continuous-evaluation-of-a-polynomial.md)
- [Uniform limits of continuous functions are continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), v1.10 (5 November 2026), §2.3.2, pp. 41–42 (power series and the infinite radius convention), and §2.4.2, Proposition 2.4.2 and proof, pp. 46–47.
- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, ed. 1.6 (August 2025), §7.4, Theorem 7.4.3 and Definition 7.4.4, pp. 111–112, and §8.1, Theorems 8.1.1–8.1.2, pp. 120–121 (differentiation on the full disc of convergence) (not read; unverified).
