# Pringsheim's theorem for nonnegative Taylor coefficients

Suppose $a_n\ge 0$ for every $n\ge 0$ and $F(z)=\sum_{n\ge 0}a_nz^n$ has radius of convergence $r\in(0,\infty)$. Then the point $z=r$ is a dominant singularity of $F$.



## Expansion

Suppose, for a contradiction, that a holomorphic function $G$ on a disc $|z-r|<\delta$ agrees with $F$ throughout its intersection with $|z|<r$. Fix a real $x$ with $0<x<r$ and $r-x<\delta/2$, and reals $y<y'$ with $r-x<y<y'<\delta-(r-x)$, so that $x+y>r$ and the closed disc $|z-x|\le y'$ lies in $|z-r|<\delta$. By Cauchy's formula on that disc, $G$ is the sum of its Cauchy power series at $x$ on $|z-x|<y'$.

Write $p_n(v_1,\dots,v_n)=a_nv_1\cdots v_n$ for the scalar power series of $F$. Its re-centred series at $x$ has coefficients $g_m=\sum_{n\ge m}\binom{n}{m}a_nx^{n-m}$, convergent series of nonnegative terms. Its radius of convergence is at least $r-x$, so it converges for $|w|<r-x$, and there its sum is $F(x+w)$; this evaluation is used only inside $|z|<r$, to identify the translated series, never beyond $r$. The re-centred series is therefore a power series of $F$ at $x$ on $|w|<r-x$. Since $G=F$ near $x$, uniqueness of power-series coefficients ([`HasFPowerSeriesAt.eq_formalMultilinearSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Uniqueness.lean#L114)) makes $g_m$ the Cauchy coefficient of $G$ of order $m$ at $x$, so $\sum_{m\ge 0}g_my^m$ converges. Put zero terms off the triangle $m\le n$ and exchange the two sums at $\mathbb R_{\ge 0}\cup\{+\infty\}$ with the root theorem [`tsum_comm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Order.lean#L371). Summing over $m$ first gives $a_n(x+y)^n$ by the finite binomial theorem, so $\sum_{n\ge 0}a_n(x+y)^n=\sum_{m\ge 0}g_my^m<\infty$, and the radius of convergence is at least $x+y>r$. The finite value comes from the translated series, not from any assumed convergence of the original series at $x+y>r$.

## Depends on

- [Dominant singularities of a Taylor series](dominant-singularity.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [The coefficients of a re-centred power series are power series in the centre](../../../../../Analysis/sequences-and-series/power-series/series-transformations-via-taylor-shifts/has-f-power-series-on-ball-change-origin.md)
- [The radius of convergence of a re-centred power series](../../../../../Analysis/sequences-and-series/power-series/series-transformations-via-taylor-shifts/change-origin-radius.md)
- [Summing a re-centred power series](../../../../../Analysis/sequences-and-series/power-series/series-transformations-via-taylor-shifts/change-origin-eval.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.3.1, Theorem IV.6 and its proof in Note IV.13, pp. 240–242](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [author errata, p. 242, lines 8 and 11](https://ac.cs.princeton.edu/errata): the exponent in the re-centred sum is $n-m$.
