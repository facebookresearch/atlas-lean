# Real roots of a Chebyshev polynomial

Let $n$ be a natural number and let $T_n$ be the real Chebyshev polynomial of the first kind of index $n$. Its multiset of real roots consists of the numbers $\cos((2k+1)\pi/(2n))$ for integer indices $0\le k<n$, each with multiplicity one. At $n=0$ there are no indices and the multiset is empty.

## Idea

For $n>0$ and $0\le k<n$, put $\theta_k=(2k+1)\pi/(2n)$. Since $n\theta_k$ is an odd multiple of $\pi/2$, the identity $T_n(\cos\theta_k)=\cos(n\theta_k)$ makes $\cos\theta_k$ a root. The $n$ angles are distinct and lie in $(0,\pi)$, where cosine is injective, so their cosines are distinct. A polynomial of degree $n$ has at most $n$ roots counted with multiplicity. These roots therefore exhaust $T_n$ and each is simple.

## Statements

- [Real roots of a Chebyshev polynomial](statement.md) — `Polynomial.Chebyshev.roots_T_real`.
