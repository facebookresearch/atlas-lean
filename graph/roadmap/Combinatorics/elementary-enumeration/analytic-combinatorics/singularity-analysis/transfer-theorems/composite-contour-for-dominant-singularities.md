# Composite contour for finitely many dominant singularities

Let $F$ be star-continuable through distinct points $\xi_1,\ldots,\xi_q$ of modulus $\rho>0$, using the indented disc $U=\bigcap_{j=1}^q\xi_jD_{R,\theta}$. Choose an angle $\phi$ with $\theta<\phi<\pi/2$ and an outer radius $s$ with $\rho<s<\rho R$, sufficiently close to $\rho$ that the local pieces described below are disjoint.

For all sufficiently large integers $n$, draw from $|z|=s$ toward each $\xi_j$ along the two rays

$$
\arg(z/\xi_j-1)=\pm\phi,
$$

and join them by the inward circular arc

$$
z=\xi_j\bigl(1+n^{-1}e^{it}\bigr),
\qquad \phi\le t\le 2\pi-\phi.
$$

The local loop $\gamma_{j,n}$ consists of those two segments and that small arc. The remaining arcs of $|z|=s$, together with the $q$ local loops, form a positively oriented composite contour $\gamma_n$ inside $U$ around the origin. If $\gamma_{\mathrm{out},n}$ is the union of the outer arcs, then

$$
[z^n]F(z)
=\frac{1}{2\pi i}\int_{\gamma_{\mathrm{out},n}}\frac{F(z)}{z^{n+1}}\,dz
 +\sum_{j=1}^q\frac{1}{2\pi i}\int_{\gamma_{j,n}}\frac{F(z)}{z^{n+1}}\,dz.
$$

The outer-arc term is $O(s^{-n})$ as $n\to\infty$.

## Depends on

- [Star-continuability at finitely many dominant singularities](star-continuability-at-dominant-singularities.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.5, Figure VI.8 and the proof of Theorem VI.5, part (i), p. 399](https://ac.cs.princeton.edu/home/AC.pdf).
