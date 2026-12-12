# Local contribution from one dominant singularity

Choose the composite contour for a function $F$ that is star-continuable through the distinct points $\xi_1,\ldots,\xi_q$ of common modulus $\rho>0$ on the indented disc $U$. Fix one index $j$, and choose the angle $\phi$, outer radius $s$, and local loops $\gamma_{j,n}$ as on the composite-contour page. Let $A$ be a finite complex linear combination of the models $M_{a,b}$, and fix one remainder model $M_{u,v}$. Write $\mathcal E$ for either $O$ or $o$, consistently in the hypothesis and conclusion. If

$$
F(z)-A(z/\xi_j)=\mathcal E\bigl(M_{u,v}(z/\xi_j)\bigr)
\qquad(z\longrightarrow\xi_j,\ z\in U),
$$

then the contribution of the local loop $\gamma_{j,n}$ satisfies

$$
\frac{1}{2\pi i}\int_{\gamma_{j,n}}\frac{F(z)}{z^{n+1}}\,dz
=\xi_j^{-n}[w^n]A(w)
+\mathcal E\bigl(\rho^{-n}n^{\operatorname{Re}u-1}(\log n)^{\operatorname{Re}v}\bigr)
$$

as $n\to\infty$. The error is measured in modulus.

## Proof bridge

After the change of variables $z=\xi_jw$, the model part is integrated on a local Delta contour at $1$. Closing that contour by the complementary arc in the model's own Delta domain gives the exact coefficient $[w^n]A(w)$; the added arc is exponentially small. For the remainder, the arguments of $1-w$ and of the logarithmic factor stay bounded on the local contour, so the complex model is comparable in modulus to the real-exponent transfer weight. The local contour bound gives the big-O estimate. For little-o, first make the remainder an arbitrarily small multiple of that weight near the apex; the rest of the loop is exponentially small.

The source proves the big-O case in the proof of Theorem VI.5, part (ii), p. 399. The little-o case is derived here from the little-o variant stated after Theorem VI.5 on p. 398 and from Theorem VI.3 on p. 390, with its proof's part (ii) on p. 392. The source evaluates the model part by extending the open loop to infinity; closing it by the complementary arc is derived here.

## Depends on

- [Composite contour for finitely many dominant singularities](composite-contour-for-dominant-singularities.md)
- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)

## Proof depends on

- [Transfer of an expansion at one singularity](single-singularity-transfer.md)
- [Big-O transfer in a Delta domain](big-o-transfer.md)
- [Little-o transfer in a Delta domain](little-o-transfer.md)
- [Local contour bounds for Delta transfer](local-transfer-contour-bound.md)
- [Change of variables in a complex line integral](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.5, Theorem VI.5 and the little-o variant following it, p. 398, and proof part (ii), p. 399](https://ac.cs.princeton.edu/home/AC.pdf); [§VI.3, Theorem VI.3, p. 390, and proof part (ii), p. 392](https://ac.cs.princeton.edu/home/AC.pdf).
