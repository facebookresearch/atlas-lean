# Multiscale decoupling quantity for separated moment-curve intervals

Let $n\ge2$ be an integer, set $M_n=n!$, and fix an integer $K\ge2M_n$. Fix intervals

$$
I_i=[a_i/K,(a_i+1)/K]\subseteq[0,1],
\qquad i=1,\ldots,M_n,
$$

where the integers $a_i$ belong to $\{0,\ldots,K-1\}$ and satisfy $|a_i-a_j|\ge2$ for $i\ne j$. Let $g\in L^1([0,1])$ be complex valued, let $0<\delta\le1$, and let $B^r\subset\mathbb R^n$ be a ball of radius $\delta^{-r}$. For $1\le t<\infty$ and $q\le r$, at scales for which the intervals $I_i$ have equal-length partitions into intervals $J_{i,q}$ of length $\delta^q$, define, with the [extension operator](moment-curve-extension-operator.md) $E^{(n)}$ and its [normalized weighted norm](moment-curve-extension-operator.md) $L^t_\sharp(w_{B^r})$,

$$
D_t(q,B^r,g)
=
\left[
\prod_{i=1}^{M_n}
\left(
\sum_{\substack{J_{i,q}\subset I_i\\|J_{i,q}|=\delta^q}}
\|E_{J_{i,q}}^{(n)}g\|_{L^t_\sharp(w_{B^r})}^2
\right)^{1/2}
\right]^{1/M_n}.
$$

The sum uses those partitions, requiring $1/(K\delta^q)$ to be a positive integer. The notation $D_t(q,B^r)$ suppresses the fixed function $g$.

## Depends on

- [Extension operator for the moment curve](moment-curve-extension-operator.md)

## Expansion

- Define the intervals $J_{i,q}\subset I_i$ of length $\delta^q$ at scales for which $1/(K\delta^q)$ is not an integer (BDG, Section 8, before Theorem 8.3).

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 8, fixed separated intervals and definition of $D_t$ preceding Theorem 8.3, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
