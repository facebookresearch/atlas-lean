# Exponential decay after clearing finite-place bounds

For a fixed twist $M$ let $V_n=H^0(X,L^{\otimes n}\otimes M)$ have global norms given by the section sup norms, and put $d_n=\dim_{\mathbb Q}V_n$. Write $\lambda(V_n)$ for the least real radius containing a rational spanning set of integral sections and $\mu(V_n)$ for the least radius containing an integral basis. Assume $\mu(V_n)\le d_n\lambda(V_n)$ for all sufficiently large $n$.

Fix $c>0$. For each sufficiently large $n$ suppose a finite rational spanning family in $V_n$ has, for every member $s$,

$$
\|s\|_{\infty,\sup}\le e^{-cn},\qquad
\|s\|_{p,\sup}\le p^{e_{p,n}}\quad\text{for every prime }p,
$$

where the $e_{p,n}$ are nonnegative integers, zero for all but finitely many $p$ at each $n$. If for some $0\le\delta<c$ one has eventually

$$
\log\max(1,d_n)+\sum_p e_{p,n}\log p\le\delta n,
$$

then $\mu(V_n)\le e^{-(c-\delta)n}$ for all sufficiently large $n$. In particular the integral sections admit a basis of strictly small sections, with the empty basis allowed when $d_n=0$.

## Depends on

- [Adelic section norms for powers with a fixed twist](section-sup-norms-for-a-fixed-twist.md)
- [Global norm on a rational vector space](global-norm-on-a-rational-vector-space.md)
- [Full-rank and basis radii of a lattice](full-rank-and-basis-radii.md)

## Proof depends on

- None beyond the statement prerequisites; the comparison of radii is an explicit hypothesis.

## Expansion

Check the source for the finite-place factors. Supply spanning families and verify the dimension and denominator growth for the given twist before applying this estimate.

## Sources

- Shouwu Zhang, *Positive Line Bundles on Arithmetic Varieties*, Journal of the American Mathematical Society 8 (1995), 187–221. The conditional estimate is derived in the contributing change.
