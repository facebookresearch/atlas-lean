# The limit of the mean block log norms

**Lemma (Paulin, §2.3, Theorem 2.6, equation (13), and Lemma 2.7, pp. 45–47, applied to matrix products).** Let $(X,\mathcal A,\mu)$ be a probability space and let $T:X\to X$ be a measurable map preserving $\mu$. Let $M$ be a measurable family of square matrices of fixed size $d\ge1$ over $\mathbb R$ or $\mathbb C$. Fix an operator norm $\|\cdot\|$ and suppose $x\mapsto\max\{0,\log\|M(x)\|\}$ is integrable, with $\log 0=-\infty$. For each positive integer $n$ and each $x\in X$, set $P_n(x)=M(T^{n-1}x)\cdots M(x)$ and $u_n(x)=\log\|P_n(x)\|$. Then $b_n=\int_X u_n\,d\mu$ is well defined in $[-\infty,\infty)$, and

$$
\lim_{n\to\infty}\frac{b_n}{n}=\inf_{n\ge1}\frac{b_n}{n}.
$$

## Proof

The product identity and submultiplicativity give $u_{m+n}\le u_m+u_n\circ T^m$ for positive integers $m,n$. Iterating the inequality gives $u_n^+\le\sum_{j=0}^{n-1}u_1^+\circ T^j$, where $u_n^+=\max\{0,u_n\}$. The sum is integrable by measure preservation, so no $b_n$ is $+\infty$. Integration and measure preservation give $b_{m+n}\le b_m+b_n$, with $-\infty$ allowed on either side.

If $b_k=-\infty$ for some positive integer $k$, this inequality gives $b_n=-\infty$ for every $n>k$, so the limit and infimum are both $-\infty$. Otherwise all the $b_n$ are real. Set $b_0=0$ and fix a positive integer $k$. Writing $n=qk+r$ with integers $q\ge0$ and $0\le r<k$ gives $b_n\le qb_k+b_r$. The remainder term $b_r/n$ tends to zero because there are only finitely many possible remainders. Thus $\limsup_{n\to\infty}b_n/n\le b_k/k$ for every $k$. Each $b_n/n$ is at least the infimum, which proves the formula, including when the infimum is $-\infty$.

## Depends on

- [Ordered product along an orbit](../../../Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/orbit-product.md)
- [Extended logarithm of the product norm](../../../Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/log-norm-product.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary 2026–27 course, §2.3, Theorem 2.6, equation (13), p. 45; positive-part and integral bounds in the proof, p. 46; Lemma 2.7 and its proof, pp. 46–47.
