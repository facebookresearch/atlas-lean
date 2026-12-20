# Conformal maps from concentric area moments

Let $F(z)=\sum_{k\ge1}a_kz^k$ be holomorphic and injective on the unit disc $\mathbb D$, with $F(0)=0$ and $a_1=F'(0)>0$ real but not necessarily known. Use fixed complex coordinates in the image plane. For $0<r<1$ observe the complex moments of the image of the **whole** concentric subdisc, using ordinary Euclidean area:

$$M_j(r)=\frac1\pi\int_{F(r\mathbb D)} w^j\,dA(w),\qquad j=0,1,2,\ldots.$$

The zeroth record is the area divided by $\pi$. For every $k\ge1$ one has

$$\lim_{r\downarrow0}\frac{M_{k-1}(r)}{r^{2k}}=a_1^k\overline{a_k}.$$

Thus positive radii approaching zero suffice to recover each coefficient (the radius sets can differ between orders). Conversely, omit **any one** order and the remaining records, even at every radius, need not identify the map. For degree at most $d$, only the orders $0,\ldots,d-1$ are needed: for order $j$ any $d-j$ distinct positive radii less than one suffice. No optimality of these sufficient radius counts is asserted.

**One radius gives local coordinates, not the preceding global reconstruction.** For polynomials of exact degree $d$ use the $2d-1$ real coefficient coordinates $a_1>0$, $a_2,\dots,a_d\in\mathbb C$, $a_d\ne0$. At radius $r=1$, take the real area moment $M_0$ and the real and imaginary parts of $M_1,\dots,M_{d-1}$. For an arbitrary coefficient vector interpret them by the polynomial extension

$$M_j=\pi^{-1}\int_{\mathbb D}F(z)^j|F'(z)|^2\,dA(z),$$

which agrees with the ordinary image moment when $F$ is univalent. If $F'$ has no zero in the open disc, the real Jacobian of this map has **nullity equal to the number of zeros of $F'$ on the unit circle, counted with multiplicity**. In particular when $F'$ has no zero on the closed disc the moment map has a smooth local inverse. The statement for another fixed radius $r$ uses $F(rz)$, and counts zeros on $|z|=r$ if there are none inside that circle. Nullity at a critical boundary point refers to unrestricted variations of the normalized polynomial coefficients, not to a tangent space of admissible shapes. No global injectivity at one radius is assumed.

## Depends on

- [Normalized univalent functions (the class $S$)](../successive-coefficients-of-starlike-functions/is-in-class-s.md)
- [Open unit disc](../../riemann-mapping-theorem/unit-disk.md)
- [Planar area](../../../../../Geometry/discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/planar-area.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Green's theorem](../../../../real-functions/multivariable-calculus/integration-in-several-variables/greens-theorem.md)
- [Inverse function theorem](../../../../calculus-in-normed-spaces/inverse-function-theorem.md)

## Expansion

A good expansion links these prerequisites:

- Integrals over the image of a univalent map: $\int_{F(V)}h\,dA=\int_Vh(F)\,|F'|^2\,dA$ for open $V\subseteq\mathbb D$ and Borel $h$ that is nonnegative or integrable on $F(V)$ (no page yet; the case $h=1$ is the page on the area of the image of an open subset of the unit disc, which this branch does not have yet).
- The coefficient formula $M_j(r)=\frac1{j+1}\sum_{k\ge j+1}k\,[z^k]F^{j+1}\,\overline{a_k}\,r^{2k}$ for the area moments of a univalent image, where $[z^k]P$ is the coefficient of $z^k$ in $P$ (no page yet).
- The first variation of the single-radius moments of a polynomial along a polynomial direction, as a circle integral of $F^j$ against a normal velocity (no page yet).
- The real dimension of the space of polynomial directions whose normal velocity vanishes on the circle, in terms of the circle zeros of $F'$ (no page yet).

## Sources

The main result is derived here.
