# Marcinkiewicz interpolation between two weak types

Let T be a sublinear homogeneous map on measurable functions for sigma-finite measure
spaces, with weak-type (p0,p0) and (p1,p1) bounds M0,M1, where 1≤p0<p1<infinity. For
p0<p<p1, put 1/p=(1-theta)/p0+theta/p1. Then $\|Tf\|_p\le
C(p_0,p_1,p)M_0^{1-\theta}M_1^\theta\|f\|_p$.

## Proof sketch

Split f at each level into its large and small parts, apply the two weak bounds, then
integrate the distribution estimate. This is the equal-input/output exponent
specialization of the source’s general Marcinkiewicz theorem.

## Depends on

- [The real interpolation K method](real-interpolation-k-method.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [checked edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), Theorem 1.3.1 and proof in its equal-exponent case, printed pp. 9–10; Theorem 5.3.2, pp. 113–114.
