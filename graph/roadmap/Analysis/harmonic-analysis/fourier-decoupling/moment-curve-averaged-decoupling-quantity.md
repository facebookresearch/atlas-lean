# Averaged decoupling quantity for the moment curve

Use $n$, $K$, $M_n$, $I_i$, $g$, $\delta$, and $D_t$ as in [Multiscale decoupling quantity for separated moment-curve intervals](moment-curve-multiscale-decoupling-quantity.md). Let $1\le p<\infty$ and $q\le s\le r$, and let $B^r\subset\mathbb R^n$ be a ball of radius $\delta^{-r}$. Given a finite, nonempty, finitely overlapping cover $\mathcal B_s(B^r)$ of $B^r$ by balls $B^s$ of radius $\delta^{-s}$, at scales where each $D_2(q,B^s,g)$ is defined, define

$$
A_p(q,B^r,s,g)
=
\left(
\frac1{|\mathcal B_s(B^r)|}
\sum_{B^s\in\mathcal B_s(B^r)}
D_2(q,B^s,g)^p
\right)^{1/p}.
$$

Here $|\mathcal B_s(B^r)|$ denotes the number of balls in the cover. The notation $A_p(q,B^r,s)$ suppresses the fixed function $g$.

## Depends on

- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [Multiscale decoupling quantity for separated moment-curve intervals](moment-curve-multiscale-decoupling-quantity.md)

## Proof depends on

None.

## Expansion

Specify the cover conventions used in the iteration, including the convention for $s=r$. The identity $A_p(q,B^r,r)=D_2(q,B^r)$ is a separate result and requires that convention. Resolve the interval-scale convention named on the $D_t$ page.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 8, definition of $A_p$ preceding Theorem 8.3, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
