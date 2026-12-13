# Local contribution from one dominant singularity

Choose the composite contour for a function $F$ that is star-continuable through the distinct points $\xi_1,\ldots,\xi_q$ of common modulus $\rho>0$ on the indented disc $U$. Fix one index $j$, and choose the angle $\phi$, outer radius $s$, and local loops $\gamma_{j,n}$ as on the composite-contour page. Let $A$ be a finite complex linear combination of the models $M_{a,b}$, and fix one remainder model $M_{u,v}$. If

$$
F(z)-A(z/\xi_j)=O\bigl(M_{u,v}(z/\xi_j)\bigr)
\qquad(z\longrightarrow\xi_j,\ z\in U),
$$

then the contribution of the local loop $\gamma_{j,n}$ satisfies

$$
\frac{1}{2\pi i}\int_{\gamma_{j,n}}\frac{F(z)}{z^{n+1}}\,dz
=\xi_j^{-n}[w^n]A(w)
+O\bigl(\rho^{-n}n^{\operatorname{Re}u-1}(\log n)^{\operatorname{Re}v}\bigr)
$$

as $n\to\infty$. The error is measured in modulus.

## Depends on

- [Composite contour for finitely many dominant singularities](composite-contour-for-dominant-singularities.md)
- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [Local contour bounds for Delta transfer](local-transfer-contour-bound.md)
- [Change of variables in a complex line integral](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Proof outline

After the change of variables $z=\xi_jw$, the model part is integrated on a local Delta contour at $1$. Closing that contour by the complementary arc in the model's own Delta domain gives the exact coefficient $[w^n]A(w)$; the added arc is exponentially small. For the remainder, the arguments of $1-w$ and of the logarithmic factor stay bounded on the local contour, so the complex model is comparable in modulus to the real-exponent transfer weight. The local contour bound gives the estimate.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.5, Theorem VI.5 and proof part (ii), pp. 398–399](https://ac.cs.princeton.edu/home/AC.pdf); [§VI.3, Theorem VI.3(i) and its proof, pp. 390–392](https://ac.cs.princeton.edu/home/AC.pdf).
