# Recovering a coefficient by weighted integration

Take the regular separated problem in the [weighted coefficient definition](weighted-eigenfunction-coefficient.md) on $[a,b]$, with weight $r$. Let $y_1,y_2,\ldots$ be real eigenfunctions for distinct eigenvalues. Suppose $f:[a,b]\to\mathbb R$ and real numbers $c_n$ satisfy

$$
f(x)=\lim_{N\to\infty}\sum_{n=1}^N c_n y_n(x)\qquad (a<x<b).
$$

For each $m\ge1$, assume $f y_m r$ is integrable and integration against $y_m r$ may be performed term by term, in the sense that

$$
\int_a^b f(s)y_m(s)r(s)\,ds
=\lim_{N\to\infty}\sum_{n=1}^N c_n\int_a^b y_n(s)y_m(s)r(s)\,ds.
$$

Then $c_m=C_r(f,y_m)$ for every $m\ge1$. The interchange of summation and integration is a hypothesis here, not a conclusion about pointwise limits.

## Depends on

- [Weighted coefficient of an eigenfunction](weighted-eigenfunction-coefficient.md)
- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Spectral theorem for regular Sturm–Liouville problems](../regular-sturm-liouville-spectral-theory/eigenfunction-basis.md): simplicity and weighted orthogonality for distinct eigenvalues.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=278), sixth edition, version 6.12, §5.1.2, Theorem 5.1.2, p. 277, for orthogonality, and §5.1.4, (5.3)–(5.4), pp. 278–279, for the conditional calculation.
