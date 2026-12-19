# Real roots of a Chebyshev polynomial

Let $n$ be a natural number and let $T_n$ be the real Chebyshev polynomial of the first kind of index $n$. Its multiset of real roots consists of the numbers $\cos((2k+1)\pi/(2n))$ for integer indices $0\le k<n$, each with multiplicity one. At $n=0$ there are no indices and the multiset is empty.

## Idea

For $n>0$, the angles lie strictly between zero and $\pi$, where cosine is injective. Multiplying each angle by $n$ gives an odd multiple of $\pi/2$, so the resulting roots are distinct.

## Statements

- [Real roots of a Chebyshev polynomial](statement.md) — `Polynomial.Chebyshev.roots_T_real`.
