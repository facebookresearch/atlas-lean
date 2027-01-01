# Superlinear integral decay comparison

A superlinear integral estimate forces a nonnegative continuous function to fall below the corresponding ODE scale along finitely many successive times.

**Lemma (Mourrat–Weber superlinear comparison).** Let $\tau>0$, $\lambda>1$, and $c>0$, and let $F:[0,\tau)\to[0,\infty)$ be continuous. Suppose that for every $0\le s<t<\tau$,

$$
\int_s^t F(r)^\lambda\,dr\le cF(s).
$$

Then there are an integer $N\ge1$ and times

$$
0=t_0<t_1<\cdots<t_N=\tau
$$

such that, for every $n<N$,

$$
F(t_n)\lesssim c^{1/(\lambda-1)}t_{n+1}^{-1/(\lambda-1)},
$$

where the implicit constant depends only on $\lambda$.

## Depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Sources

- J.-C. Mourrat and H. Weber, *The dynamic $\Phi^4_3$ model comes down from infinity*, Comm. Math. Phys. 356 (2017), 673–753, Section 7, Lemma 7.3 and equations (7.9)–(7.13), [Springer](https://doi.org/10.1007/s00220-017-2997-4).
