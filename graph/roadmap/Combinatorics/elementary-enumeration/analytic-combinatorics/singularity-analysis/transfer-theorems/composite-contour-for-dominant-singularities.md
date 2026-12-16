# Composite contour for finitely many dominant singularities

Let $F$ be star-continuable through distinct points $\xi_1,\ldots,\xi_q$ of modulus $\rho>0$ on the indented disc $U=\bigcap_{j=1}^q\xi_jD_{R,\theta}$. Fix $0<\delta<1/2$. Choose an angle $\phi$ with $\theta<\phi<\pi/2$ and an outer radius $s$ with $\rho<s<\rho R$, sufficiently close to $\rho$ that the local pieces below are disjoint and the unique positive number $r_s$ satisfying

$$
|1+r_se^{i\phi}|=s/\rho
$$

is less than $\delta$.

For all sufficiently large integers $n$, take the small arc $C_n$ from [Local contour bounds for Delta transfer](local-transfer-contour-bound.md), with $\phi$ in place of its angle, and the segments

$$
w=1+re^{\pm i\phi},\qquad 1/n\le r\le r_s.
$$

The local loop $\gamma_{j,n}$ is the image of this arc and the two segments under $w\mapsto\xi_jw$. The remaining arcs of $|z|=s$, together with the $q$ local loops, form a positively oriented composite contour $\gamma_n$ inside $U$ around the origin. If $\gamma_{\mathrm{out},n}$ is the union of the outer arcs, then

$$
[z^n]F(z)
=\frac{1}{2\pi i}\int_{\gamma_{\mathrm{out},n}}\frac{F(z)}{z^{n+1}}\,dz
 +\sum_{j=1}^q\frac{1}{2\pi i}\int_{\gamma_{j,n}}\frac{F(z)}{z^{n+1}}\,dz.
$$

The outer-arc term is $O(s^{-n})$ as $n\to\infty$.

## Depends on

- [Star-continuability at finitely many dominant singularities](star-continuability-at-dominant-singularities.md)
- [Local contour bounds for Delta transfer](local-transfer-contour-bound.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Proof outline

The Delta-domain definition implies that $U$ contains the open disc $|z|<\rho$ and every point of $|z|=\rho$ other than the $\xi_j$, lies in $|z|<\rho R$, and near $\xi_j$ omits the closed wedge

$$
\{\xi_j(1+re^{it}):r\ge0,\ |t|\le\theta\}.
$$

Each $\xi_jD_{R,\theta}$, and hence $U$, is star-shaped about $0$. Because $r_s<\delta$, the local segments shorten those of the local-contour page, so its bound applies.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.5, Figure VI.8 and the proof of Theorem VI.5, part (i), p. 399](https://ac.cs.princeton.edu/home/AC.pdf); [§VI.3, proof of Theorem VI.3 and Figure VI.6, pp. 390–392](https://ac.cs.princeton.edu/home/AC.pdf) for the local loop.
