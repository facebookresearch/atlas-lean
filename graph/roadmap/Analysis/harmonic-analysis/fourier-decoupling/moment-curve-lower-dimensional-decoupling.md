# Lower-dimensional decoupling for moment-curve arcs

Let $n$ and $k$ be integers with $3\le k\le n$, let $2\le p<\infty$, let $I=[t_0,t_0+\sigma]\subseteq[0,1]$ with $\sigma>0$, and let $g\in L^1([0,1])$ be complex valued. Here $E^{(n)}$ is the [extension operator](moment-curve-extension-operator.md), $L^p_\sharp(w_B)$ its [normalized weighted norm](moment-curve-extension-operator.md), and $V_{p,k-1}$ the [decoupling constant](moment-curve-extension-decoupling-constant.md) in dimension $k-1$. Let $B\subset\mathbb R^n$ be a ball of radius $R=\sigma^{-(k-1)}$. At scales for which the interval sums and $V_{p,k-1}(\sigma)$ are defined, one has

$$
\|E_I^{(n)}g\|_{L^p_\sharp(w_B)}
\lesssim V_{p,k-1}(\sigma)
\left(
\sum_{\substack{J\subset I\\|J|=R^{-1/(k-1)}}}
\|E_J^{(n)}g\|_{L^p_\sharp(w_B)}^2
\right)^{1/2}.
$$

The sum is over an equal-length partition of $I$. At this radius $R^{-1/(k-1)}=\sigma$, so the partition has the single interval $J=I$; the page does not claim an estimate for larger balls. The symbol $\lesssim$ denotes an inequality up to a constant independent of the scale, ball and function, depending only on the dimension and the Lebesgue index.

## Depends on

- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [Moment-curve extension decoupling constant](moment-curve-extension-decoupling-constant.md)
- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- [Lower-degree approximation for short moment-curve arcs](moment-curve-lower-degree-approximation.md)

## Expansion


- Correct the scales of the larger-ball estimate. With intervals of length $R^{-1/(k-1)}$ it is false in general: for $n=k=3$, $p=16$, $\sigma=1$, $g=1$, $R=m^2$ and a ball centred at zero, $V_{p,2}(1)=1$. The left side is at least $c\,m^{-3/8}$, from a fixed neighbourhood of zero, and the right side is at most $C\,m^{-1/2}$, from $m$ pieces bounded by $1/m$.
- Prove that after the change of variables $s=t-t_0$ the arc $\{\gamma_k(s):s\in[0,\sigma]\}$ lies within an $O(R^{-1})$-neighborhood of the moment curve of degree $k-1$, and that decoupling on balls of radius $R$ transfers from that curve to the arc (BDG, proof of Lemma 8.2).

[Lower-degree approximation for short moment-curve arcs](moment-curve-lower-degree-approximation.md) supplies the geometric comparison in the translated parameter for all $3\le k\le n$ at the reduced scale $R\asymp\sigma^{-(k-1)}$. The remaining step at this scale is to justify the transfer of the weighted decoupling estimate. The stated larger-ball estimate is false; correct its scales before attempting a transfer.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 2 and Section 8, Lemma 8.2 and its proof, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
