# Averaged decoupling quantity for the moment curve

Use $n$, $K$, $M_n$, $I_i$, $g$, $\delta$, and the [multiscale quantity $D_t$](moment-curve-multiscale-decoupling-quantity.md). Let $1\le p<\infty$ and $q\le s\le r$, and let $B^r\subset\mathbb R^n$ be a ball of radius $\delta^{-r}$. Given a finite, nonempty, finitely overlapping cover $\mathcal B_s(B^r)$ of $B^r$ by balls $B^s$ of radius $\delta^{-s}$, at scales where each $D_2(q,B^s,g)$ is defined, define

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

## Expansion

- Define the finitely overlapping cover $\mathcal B_s(B^r)$ of $B^r$ by balls of radius $\delta^{-s}$, including the case $s=r$ (BDG, Section 8, before Theorem 8.3).

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 8, definition of $A_p$ preceding Theorem 8.3, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
