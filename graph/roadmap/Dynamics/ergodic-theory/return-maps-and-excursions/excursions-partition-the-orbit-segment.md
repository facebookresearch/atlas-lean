# The excursions partition an orbit segment of the induced map

Let $T$ be a measurable map of a measurable space $X$, let $Y\subseteq X$ be measurable, and let $\varphi$ and $T_Y$ be the [positive return time and the induced map](return-clock-and-section-law.md) of $Y$. For $y\in Y$ and $m\ge1$ put $\varphi_0(y)=0$ and $\varphi_m(y)=\sum_{j=0}^{m-1}\varphi(T_Y^jy)$. Let $y\in Y$ be such that $\varphi(T_Y^jy)<\infty$ for $0\le j<m$. Then:

1. $T_Y^jy=T^{\varphi_j(y)}y$ for $0\le j\le m$, and $0=\varphi_0(y)<\varphi_1(y)<\dots<\varphi_m(y)$ are the times $n$ with $0\le n\le\varphi_m(y)$ at which $T^ny\in Y$.
2. The set $\{0,1,\dots,\varphi_m(y)-1\}$ is the disjoint union of the $m$ excursions $\{\varphi_j(y),\dots,\varphi_{j+1}(y)-1\}$, $0\le j<m$, of the lengths $\varphi(T_Y^jy)$.
3. For a function $f:X\to[0,\infty]$ put $S_nf(x)=\sum_{i=0}^{n-1}f(T^ix)$, and $f_Y(y')=\sum_{i=0}^{\varphi(y')-1}f(T^iy')$ for every $y'\in Y$ with $\varphi(y')<\infty$. Then

    $$
    S_{\varphi_m(y)}f(y)=\sum_{j=0}^{m-1}f_Y(T_Y^jy).
    $$

The function $f_Y$ is defined here at every point with a finite return time. For a conservative ergodic map and measurable $f$ it agrees with the [induced function](induced-function.md) on the recurrent points of $Y$.

If $T$ preserves a measure $\mu$ and is conservative, the condition on $y$ holds for almost every $y\in Y$ and every $m$.

## Depends on

- [Return times, invariant section probability and induced ergodicity](return-clock-and-section-law.md)
- [Summing an observable over one excursion](induced-function.md)

## Proof depends on

- [Return times, invariant section probability and induced ergodicity](return-clock-and-section-law.md), for the recurrence of almost every point of $Y$ under a conservative map

## Expansion

Compare the statement with the proof of Lemma 2(i) in the lecture notes cited on the page of the occupation identity.

## Sources

- R. Zweimüller, *Surrey Notes on Infinite Ergodic Theory*, lecture notes, 2009, Section 3, proof of Lemma 2(i), p. 14 (not read; unverified): background, for the decomposition of an orbit into excursions.
- The statement and its proof are derived here.
