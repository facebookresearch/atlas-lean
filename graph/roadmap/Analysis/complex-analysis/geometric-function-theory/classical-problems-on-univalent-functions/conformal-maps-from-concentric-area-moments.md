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

- [Normalized univalent functions (the class $S$)](../successive-coefficients-of-starlike-functions/is-in-class-s.md): $F/a_1$ has the class-$S$ normalization. The reality and positivity of $a_1$ remove rotations of the source disc, which are invisible in the concentric images; fixing $F(0)=0$ also specifies their marked center. The scale $a_1$ has not been divided out of the physical measurements.

## Proof depends on

- [Green's theorem](../../../real-functions/multivariable-calculus/greens-theorem.md): for $r<1$ the boundary is a smooth Jordan curve with the positive orientation induced by $F$. In complex notation Green's formula gives $M_j(r)=(2\pi i)^{-1}\oint w^j\bar w\,dw$, since $d(w^j\bar w\,dw)=2i w^j\,dA$. Equivalently change variables $w=F(z)$ with Jacobian $|F'|^2$. Write $[z^k]P$ for the coefficient of $z^k$. Orthogonality on the disc gives $\pi^{-1}\int_{|z|<r} z^{k-1}\bar z^{l-1}dA=\delta_{kl}r^{2k}/k$ for $k,l\ge1$. Using $F^jF'=(F^{j+1})'/(j+1)$ yields

$$M_j(r)=\frac1{j+1}\sum_{k\ge j+1}k\,[z^k]F^{j+1}\,\overline{a_k}\,r^{2k}.$$

All power series can be integrated on a fixed smaller closed disc by uniform absolute convergence, so the quotient by $r^{2j+2}$ tends to its constant coefficient. Since $[z^{j+1}]F^{j+1}=a_1^{j+1}$, this proves the small-radius formula. Take the positive square root for $a_1$ from the area, then divide by the known $a_1^k$ for the other coefficients. The Taylor expansion recovers the entire map on $\mathbb D$.

To see why zeroth order cannot be dropped, concentric discs of different scales have all positive-order moments zero. For the omission of order $k-1$, $k\ge2$, use $F_\eta(z)=z+\eta z^k$ with $0<k|\eta|<1$. These are injective even on the closed disc: the perturbation in any divided difference has modulus at most $k|\eta|$. Choose distinct parameters of the same modulus. The areas agree. In the series for a positive-order moment only the term at index $k$ can contribute, and $[z^k](z+\eta z^k)^{j+1}$ vanishes for $j\ge1$ unless $j+1=k$, when it equals one. Thus exactly the missing order can distinguish the two maps. With a degree bound this argument proves indispensability of all orders $0,\ldots,d-1$ for universal recovery in that class.
- [Evaluation of the Lagrange interpolation polynomial](../../../approximation-theory/lagrange-interpolation/eval-interpolate-univ-eq-eval-interpolan.md): for degree at most $d$, $M_j(r)/r^{2j+2}$ is a polynomial in $s=r^2$ of degree at most $d-j-1$, by the coefficient formula. At distinct nodes $s_i=r_i^2$ of the prescribed count its value at zero is $\sum_i [M_j(r_i)/r_i^{2j+2}]\prod_{l\ne i}(-s_l)/(s_i-s_l)$. Indeed the Lagrange expression is a polynomial of the same degree bound and agrees at every node, so subtraction gives zero. Apply it to real and imaginary parts, or directly to the complex values. These constant terms are precisely the required leading coefficients above.
- [Inverse function theorem](../../../calculus-in-normed-spaces/inverse-function-theorem.md): to analyze the single-radius map we compute its differential rather than infer it from the many-radius identification. Write $z=e^{it}$ on the unit circle, $Z=zF'(z)$, and let $G$ be a polynomial variation of degree at most $d$, $G(0)=0$, $G'(0)\in\mathbb R$. The boundary expression for the polynomial extension is $(2\pi i)^{-1}\int F^j\bar F\,dF$ even without boundary injectivity: pulling the one-form back to the closed source disc and applying Green's formula there gives exactly its defining area integral. Differentiate along $F+\tau G$ at real $\tau=0$ and integrate $F^j\bar F\,dG$ by parts on the closed circle. The terms containing $jF^{j-1}G\bar F\,dF$ cancel, leaving $F^j(\bar G\,dF-G\,d\bar F)$. Therefore

$$\dot M_j=\frac1{2\pi}\int_0^{2\pi} F(e^{it})^j H(t)\,dt,\qquad H=2\operatorname{Re}(G\bar Z).$$

Both $G$ and $Z$ have only powers $1,\ldots,d$, so $H$ is a real trigonometric polynomial of degree at most $d-1$. Its vanishing is equivalent to the vanishing of the indicated $d$ moments of $H$. To see the nontrivial implication, $F^j$ starts with $a_1^j z^j$. At $j=d-1$ only $a_1^{d-1}$ times the Fourier coefficient of $H$ at index $-(d-1)$ can contribute. Descend through $j=d-2,\ldots,1$: coefficients at lower negative indices have already vanished and the nonzero diagonal multipliers are $a_1^j$. At $j=0$ the mean vanishes, and reality gives the positive-index coefficients by conjugation. This argument also works for $d=1$, when only the mean occurs.

It remains to count variations with $H=0$. Away from zeros of $F'$ on the circle this is equivalent to $R=G/(zF')$ having purely imaginary boundary values. The apparent pole at zero is removable, since $G(0)=0$ and $F'(0)>0$. This rational function is bounded at infinity because $F$ has **exactly** degree $d$. With no zeros of $F'$ in the open disc, $R$ has no poles there. Imaginary boundary values imply the rational identity

$$R(z)=-\overline{R(1/\bar z)}.$$

Indeed it holds at every regular point of the circle, so after clearing denominators the two rational functions agree identically. Any exterior pole would reflect to an interior pole. Consequently the only possible poles are circle roots of $F'$, with orders at most their multiplicities. Conversely take a rational function bounded at infinity with only these poles, satisfying the reflection identity and $\operatorname{Im}R(0)=0$. Then $G=zF'R$ is a polynomial of degree at most $d$ with $G(0)=0$, $G'(0)\in\mathbb R$. The normal velocity $H$ vanishes off the boundary critical points, hence everywhere by continuity. This gives a real-linear bijection onto the Jacobian kernel.

Let $m$ be the total permitted pole order. The complex space of rational functions with these pole bounds and bounded at infinity has dimension $m+1$ by partial fractions (the constant and the principal parts). Reflection with the minus sign is a conjugate-linear involution of this space, including at zero and infinity. Its fixed space has real dimension $m+1$: every vector $v$ splits uniquely as $u+iw$ with fixed vectors $u=(v+v^*)/2$ and $w=(v-v^*)/(2i)$, where the star denotes this involution. Finally $\operatorname{Im}R(0)=0$ removes exactly one real dimension, since the fixed space includes the constant $i$. This proves nullity $m$, including repeated boundary roots and the zero-kernel case. For example $F(z)=z+z^d/d$ for $d\ge2$ has $d-1$ simple circle critical points and is injective in the open disc: $\operatorname{Re}F'(z)>0$ there, so every divided difference, the average of $F'$ along a segment, has positive real part.

When $m=0$ the derivative is a real isomorphism between spaces of dimension $2d-1$, so the inverse function theorem gives smooth local coordinates for the ambient polynomial moment map. They distinguish nearby univalent polynomials in particular. If the base polynomial is injective on the **closed** disc and regular there, this injectivity persists for sufficiently small coefficient changes: its divided difference extends continuously and nonvanishingly to the compact product of two closed discs (on the diagonal it is $F'$), hence has a positive lower modulus bound. This last observation is not needed for the ambient nullity count.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=412), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix A.1.1, (A.1.4), printed p. 402, for the positively oriented planar Green formula. Coefficient recovery, necessity of the moment orders, finite-radius inversion, local moment coordinates and the real Jacobian-nullity count are deductions here.
