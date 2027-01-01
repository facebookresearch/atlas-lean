# Normalized newforms of weight two

Let $N$ be a positive integer, and let $S_2(N)$ be the space of cusp forms of weight $2$ on $\Gamma_0(N)$, functions on the upper half-plane $\mathfrak H$. For a prime $p$, denote the [Hecke operator away from the level](../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-operators-on-q-expansions/hecke-operator/hecke-tlin-2.md) by $T_p$ when $p\nmid N$, and the [Hecke operator at a prime dividing the level](../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-operators-on-q-expansions/hecke-operator/hecke-ulin-2.md) by $U_p$ when $p\mid N$. On $g\in S_2(N)$ their actions at $z\in\mathfrak H$ are

$$\begin{aligned}
(T_p g)(z)&=\frac1p\sum_{j=0}^{p-1}g\!\left(\frac{z+j}{p}\right)+p\,g(pz), &&p\nmid N,\\
(U_p g)(z)&=\frac1p\sum_{j=0}^{p-1}g\!\left(\frac{z+j}{p}\right), &&p\mid N.
\end{aligned}$$

Let $S_2^{\mathrm{new}}(N)\subseteq S_2(N)$ be the [new subspace](../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/oldforms-and-level-raising/new-submodule-gamma0.md) in weight $2$, the orthogonal complement of the [old subspace](../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/oldforms-and-level-raising/old-submodule-gamma0.md). A form $f\in S_2^{\mathrm{new}}(N)$ is a normalized newform of weight two and level $N$ if it is an eigenvector of $T_p$ for every prime $p\nmid N$ and of $U_p$ for every prime $p\mid N$, and its first Fourier coefficient at infinity is $1$. The coefficient convention is $f(z)=\sum_{n\ge 1}a_n(f)q^n$ with $q=e^{2\pi iz}$, so the normalization is $a_1(f)=1$. The condition is at all primes; the definition in [Is Gamma0 Newform](../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/oldforms-and-level-raising/is-gamma0-newform.md) asks for it only at the primes $p\nmid N$.

## Depends on

- [Old Submodule Gamma0](../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/oldforms-and-level-raising/old-submodule-gamma0.md)
- [New Submodule Gamma0](../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/oldforms-and-level-raising/new-submodule-gamma0.md)
- [Hecke TLin](../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-operators-on-q-expansions/hecke-operator/hecke-tlin-2.md)
- [Hecke ULin](../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-operators-on-q-expansions/hecke-operator/hecke-ulin-2.md)

## Proof depends on

None.

## Sources

- H. Darmon, Rational points on modular elliptic curves, CBMS Regional Conference Series in Mathematics 101, American Mathematical Society, 2004, author's version: https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf. §2.3, Corollary 2.9 and the following paragraph, p. 17; §2.2, equations (2.6)–(2.8), pp. 14–15. Darmon writes $T_p$ also for the operator denoted here by $U_p$ when $p\mid N$.
