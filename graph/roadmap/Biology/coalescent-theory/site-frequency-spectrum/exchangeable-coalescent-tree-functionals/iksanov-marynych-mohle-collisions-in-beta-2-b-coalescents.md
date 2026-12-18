# Iksanov-Marynych-Mohle limit theorem for the number of collisions in Beta(2,b)-coalescents

For the $\mathrm{Beta}(2,b)$-coalescent the number of collisions needed to merge $n$ blocks is about $(\log n)^2/(2\zeta(2,b))$ and, suitably centred, is asymptotically normal.

Let $b \gt 0$ and let $X_n$ be the number of collision events before the $\Lambda$-coalescent with $\Lambda = \mathrm{Beta}(2,b)$, started from $n$ blocks, reaches a single block. Let $\zeta(z,b) = \sum_{i \ge 0}(i+b)^{-z}$ be the Hurwitz zeta function and set $m_1 = \zeta(2,b)$ and $m_2 = 2\zeta(3,b)$, the first two moments of the measure $e^{-bt}(1-e^{-t})^{-1}dt$ on $(0,\infty)$.

**Theorem (Iksanov, Marynych and Möhle, 2009).** $X_n/(\log n)^2 \to 1/(2m_1)$ almost surely, $\operatorname{Var}(X_n) = \frac{m_2}{3m_1^3}(\log n)^3 + O((\log n)^2)$, and

$$
\frac{X_n - \frac{(\log n)^2}{2m_1}}{\sqrt{\frac{m_2}{3m_1^3}(\log n)^3}} \xrightarrow{\ d\ } \mathcal N(0,1) \qquad (n \to \infty).
$$

The proof starts from the recursion $X_n \overset{d}{=} X_{n-I_n} + 1$, where $n - I_n$ is the block count after the first collision and $P(I_n = k) = \Gamma(n-k+b-1)\Gamma(n+1)/\bigl((k+1)\Gamma(n-k)\Gamma(n+b)H(n,b)\bigr)$ with $H(n,b) = b/(b+n-1) + \Psi(b+n-1) - \Psi(b) - 1$.

## Depends on

- [The Beta-coalescent measure on the unit interval](../../multiple-merger-coalescents/merger-rates-and-beta-coalescents/beta-lambda.md)
- [Closed form of the Beta-coalescent rates](../../multiple-merger-coalescents/merger-rates-and-beta-coalescents/merger-rate-beta-lambda.md)

## Proof depends on

- [Dust criterion for Λ-coalescents](../../multiple-merger-coalescents/merger-rates-and-beta-coalescents/dust-criterion-for-lambda-coalescents.md)
- [Poisson construction of the Λ-coalescent](../../coalescents/poisson-construction-of-lambda-coalescents.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The $\mathrm{Beta}(2,b)$ merger rates, the law of $I_n$ and the recursion for $X_n$.
2. Asymptotic expansions of all moments $\mathbb E[X_n^k]$ by induction on $k$, with the constants $m_1$, $m_2$ and $c = -\Psi(b) - 1$.
3. The dust property, the subordinator built from the frequencies of singletons, and a central limit theorem for the number of collisions.

## Sources

- [Iksanov, Marynych and Möhle, *On the number of collisions in beta (2, b)-coalescents*, Bernoulli (2009)](https://doi.org/10.3150/09-bej192)
