# Normalized newforms of weight two

Let $N$ be a positive integer. For a prime $p$, denote the [Hecke operator away from the level](../../NumberTheory/not-yet-classified/hecke-operator/hecke-tlin-2.md) by $T_p$ when $p\nmid N$, and the [Hecke operator at a prime dividing the level](../../NumberTheory/not-yet-classified/hecke-operator/hecke-ulin-2.md) by $U_p$ when $p\mid N$. On $g\in S_2(N)$ their actions at $z\in\mathfrak H$ are

$$\begin{aligned}
(T_p g)(z)&=\frac1p\sum_{j=0}^{p-1}g\!\left(\frac{z+j}{p}\right)+p\,g(pz), &&p\nmid N,\\
(U_p g)(z)&=\frac1p\sum_{j=0}^{p-1}g\!\left(\frac{z+j}{p}\right), &&p\mid N.
\end{aligned}$$

A form $f\in S_2^{\mathrm{new}}(N)$ is a normalized newform of weight two and level $N$ if it is an eigenvector of $T_p$ for every prime $p\nmid N$ and of $U_p$ for every prime $p\mid N$, and its first Fourier coefficient at infinity is $1$. The coefficient convention is $f(z)=\sum_{n\ge 1}a_n(f)q^n$ with $q=e^{2\pi iz}$, so the normalization is $a_1(f)=1$.

## Depends on

- [The old subspace of weight-two cusp forms](weight-two-old-subspace.md)
- [The new subspace of weight-two cusp forms](weight-two-new-subspace.md)
- [Hecke TLin](../../NumberTheory/not-yet-classified/hecke-operator/hecke-tlin-2.md)
- [Hecke ULin](../../NumberTheory/not-yet-classified/hecke-operator/hecke-ulin-2.md)

## Proof depends on

None.

## Sources

- H. Darmon, Rational points on modular elliptic curves, CBMS Regional Conference Series in Mathematics 101, American Mathematical Society, 2004, author's version: https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf. §2.3, Corollary 2.9 and the following paragraph, p. 17; §2.2, equations (2.6)–(2.8), pp. 14–15. Darmon writes $T_p$ also for the operator denoted here by $U_p$ when $p\mid N$.
