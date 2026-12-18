# Local contour bounds for Delta transfer

Fix $0<\theta<\pi/2$, $0<\delta<1/2$ and real exponents $a,b$. For integers $n$ with $1/n<\delta$, let $C_n$ be the arc $w=1+n^{-1}e^{it}$ with $\theta\le t\le 2\pi-\theta$. Let $S_{n,+}$ and $S_{n,-}$ be the two segments $w=1+re^{\pm i\theta}$ with $1/n\le r\le\delta$. Put

$$
W(w)=|1-w|^{-a}\bigl(\log(1/|1-w|)\bigr)^b .
$$

There is a constant $A$ depending only on $a,b,\theta,\delta$ such that, for all sufficiently large $n$,

$$
\int_{C_n\cup S_{n,+}\cup S_{n,-}} W(w)|w|^{-n-1}\,|dw|
\le A n^{a-1}(\log n)^b .
$$

The integral sums the three integrals with respect to arc length. Hence if $K\ge0$ and $|F(w)|\le K W(w)$ on these pieces, the same bound for the absolute integral with $|F(w)|$ in place of $W(w)$ carries the explicit factor $K$; shortening the segments cannot increase the positive integral.


## Expansion

The small arc has length at most $2\pi/n$ and $|w|\ge1-1/n$ there. On a side, $|w|\ge1+r\cos\theta$ and $\log(1+r\cos\theta)\ge c r$ for $0\le r\le\delta$, with a fixed $c>0$. Use $t=nr$ and keep the $1/n$ from arc length, with kernel exponent $-n-1$. For $1\le t\le\sqrt n$, compare $\log(n/t)$ with $\log n$. Parametrise the side by its real distance from $1$ and integrate the pointwise majorant against arc length, rather than taking its supremum on the entire side. On $t\ge1$, $t^{-a}$ is bounded by $t^m$ for an integer $m\ge\max(0,-a)$, so the exponential moment bound applies after scaling. On $\sqrt n<t\le n\delta$, use the exponential tail; the log is bounded below by $\log(1/\delta)>0$, which also covers $b<0$. In applications the rest of the contour is handled separately, away from the apex.

## Proof depends on

- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)
- [Integrability of $e^{-t} t^n$ on $(0, \infty)$](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-logarithmic-and-sine-integrals/exponential-integral/integrable-on-exp-neg-mul-pow.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.3, Theorem VI.3(i), proof parts (1)–(2) and extension to logarithmic factors, pp. 390–392](https://ac.cs.princeton.edu/home/AC.pdf); [authors’ errata, p. 391 entries for the rescaled side integral](https://ac.cs.princeton.edu/errata).
