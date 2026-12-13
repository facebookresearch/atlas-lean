# Finite Blaschke maps from boundary fixed-point data

Fix a point $\tau$ on the unit circle. Consider **nonidentity, nonconstant** finite Blaschke products $B$ fixing $\tau$ with multiplier $0<\delta=B'(\tau)\le1$. These rational maps extend across the circle, so at a boundary fixed point the angular derivative equals the ordinary derivative and is real and positive. Prescribe **all** the other boundary fixed points $\tau_1,\ldots,\tau_m$ (distinct and different from $\tau$) and their multipliers $\lambda_j$. The list may be empty. No interior normalizing value is imposed.

Choose once and for all a conformal fractional-linear coordinate $w=L(z)$ taking the disc to the upper half-plane and $\tau$ to infinity; write $t_j=L(\tau_j)$. Other fixed points must have $\lambda_j>1$. Set $\beta_j=(\lambda_j-1)^{-1}$ and $M=\sum_j\beta_j$. The complete list of maps, in this *fixed* coordinate, is $B=L^{-1}\circ F\circ L$, where

$$ F(w)=w-\frac{1}{G(w)},\qquad G(w)=Aw+C+\sum_{j=1}^m\frac{\beta_j}{t_j-w}.$$

There are three mutually exclusive cases:

- **Hyperbolic**, $\delta<1$: a solution exists precisely when $m\ge1$ and $M=\delta/(1-\delta)$. It is unique, with $A=C=0$, and has degree $m$.
- **Parabolic double**, $\delta=1$ and the marked point is a zero of multiplicity two of map minus identity in a local coordinate: $A=0$ and $C$ is any nonzero real number. The degree is $m+1$.
- **Parabolic triple**, $\delta=1$ and multiplicity three: $A>0$ and $C$ is any real number. The degree is $m+2$. There is no higher finite multiplicity under the hypotheses.

If $\delta=1$ is given without multiplicity, both parabolic families are allowed. Apart from the marked point the prescribed repelling fixed points are simple. A marked nonrepelling point therefore cannot be replaced by a second nonrepelling point of the same map.

**The free parameters are measured by local derivatives.** In the local coordinate $q=-1/w$ at the marked point write $f(q)=-1/F(-1/q)$. In the double case,

$$f(q)=q-q^2/C+(1+M)q^3/C^2+O(q^4);$$

in the triple case,

$$f(q)=q+q^3/A+Cq^4/A^2+O(q^5).$$

Thus in the double case one quadratic coefficient selects the map, while in the triple case the cubic and quartic coefficients select it. Higher jet coefficients depend on the chart; it is the type and multiplier, not the displayed numerical coefficients, that are coordinate invariant.

## Depends on

- [Blaschke factors](blaschke-factor.md): write a nonconstant finite product as a unimodular constant times factors $(z-a)/(1-\bar a z)$ with $|a|<1$, counting multiplicities (for $a=0$ use $z$). Unimodular choices of phase for the individual factors do not matter. Each maps the unit circle to itself and has no poles on the closed disc. Differentiating the argument on the circle gives $\zeta B'(\zeta)/B(\zeta)=\sum_a(1-|a|^2)/|\zeta-a|^2>0$ for $|\zeta|=1$: take the logarithmic derivative of each factor and use $\bar\zeta=1/\zeta$. At a fixed point this is precisely $B'(\zeta)$. In particular conjugating to a real boundary coordinate preserves the multiplier, and the point at infinity is a simple pole of $F$ since the derivative in the local coordinate there is nonzero. Its Laurent expansion begins $F(w)=w/\delta+d_0+O(w^{-1})$ with real $d_0$, by reflection. One may use $L(z)=i(1+\bar\tau z)/(1-\bar\tau z)$, obtained from the half-plane/disc map by reorienting the circle.

## Proof depends on

- [Schwarz–Pick lemma](../../geometric-function-theory/schwarz-pick-lemma/schwarz-pick.md): the displacement $H(w)=F(w)-w$ has nonnegative imaginary part, a crucial consequence of the **nonrepelling** assumption, not true of an arbitrary rational half-plane self-map. In half-plane coordinates Schwarz–Pick gives

$$\frac{\operatorname{Im}F(w)\operatorname{Im}F(iY)}{|F(w)-\overline{F(iY)}|^2}\ge\frac{\operatorname{Im}w\,Y}{|w+iY|^2}.$$

Indeed conjugation by a Cayley map gives contraction of $|(w-z)/(w-\bar z)|$; subtract its square from one. Multiply by $Y$ and send $Y\to\infty$, using $F(iY)/(iY)\to1/\delta$, to get $\operatorname{Im}F(w)\ge\operatorname{Im} w/\delta$. The displacement is not identically zero, since the identity was excluded. It is real rational (real boundary values on an interval imply reflection as a rational identity). It either has strictly positive imaginary part throughout the upper half-plane, by the open mapping theorem, or is a nonzero real constant. Hence $G=-1/H$ is either a real constant or holomorphic with positive imaginary part there and is real rational in either case. Its finite real poles are exactly the finite fixed points of $F$, not the poles of $F$.
- [Partial fraction decomposition over $\mathbb{R}$](../../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-real.md): a real rational function such as $G$ with nonnegative imaginary part on the upper half-plane has only real poles, by holomorphy and reflection. At a real pole the leading Laurent term is $c(w-t)^{-k}$ with $c$ real; for $k\ge2$ its imaginary part has both signs along rays in the upper half-plane. Thus every pole is simple and its residue is strictly negative. At infinity the polynomial part has degree at most one by the same sign test on upper half-plane rays, and its linear coefficient is nonnegative. Partial fractions therefore give the stated representation with $A\ge0$, $C$ real and positive pole weights. This is the rational specialization of the Herglotz representation, with a direct sign proof. At a finite pole $t_j$, $-1/G(w)=(w-t_j)/\beta_j+O((w-t_j)^2)$, proving $\lambda_j=1+1/\beta_j$ and the necessity of the stated data. At finite points where $G$ is regular, $-1/G$ cannot vanish. Thus no other finite fixed points have been lost.

**Realization.** For any indicated parameters $G$ has positive imaginary part in the upper half-plane unless it is a nonzero real constant. Then $F=w-1/G$ takes that half-plane into itself, has real boundary values in the extended real line, and extends rationally across the real circle. The constant-$G$ case gives a real translation and has the same mapping properties. Conjugation back gives a rational map into the disc taking the circle to the circle. A pole of $F$ on the real circle is carried by $L^{-1}$ to an ordinary circle value, not to a pole of $B$; disc poles are excluded since the conjugate map is disc-valued. To check it is a finite Blaschke product, divide by the factors corresponding to its finitely many interior zeros, with multiplicities. The quotient is rational, has no interior zeros or poles and has modulus one on the circle. Reflection $Q(z)=1/\overline{Q(1/\bar z)}$, initially on the circle and hence a rational identity, excludes exterior zeros and poles as well, including at infinity. Thus $Q$ is a unimodular constant. The degree of the resulting product equals the rational degree (interior zeros and exterior poles cannot cancel). This proves realization without allowing arbitrary upper-half-plane self-maps as substitutes for finite products.

**Multiplicity, jets and degree.** If $A=C=0$, $G$ must have at least one pole (otherwise $G=0$ is not a reciprocal). It equals $-M/w+O(w^{-2})$ at infinity. Hence $F(w)=(1+1/M)w+O(1)$ and $f'(0)=M/(1+M)<1$. With the full finite list known every coefficient of $G$ is now prescribed. If $A=0$, $C\ne0$, one has $G(-1/q)=C+Mq+O(q^2)$. If $A>0$, one has $G(-1/q)=-A/q+C+O(q)$. In both cases expansion of the exact identity $f(q)=q/(1+q/G(-1/q))$ gives the displayed jets. Their first nonzero differences from $q$ give multiplicity two and three, respectively, and invert uniquely for the stated parameters. The coordinate change at a fixed point has nonzero derivative, so the vanishing order of map minus identity does not depend on this choice.

For the rational degree write $G=N/D$, $D=\prod_j(w-t_j)$. There is no common root as each pole has nonzero weight. Thus $F=(wN-D)/N$ has no cancellation either. In the hyperbolic case $N$ has degree $m-1$ with leading coefficient $-M$, so $wN-D$ has degree $m$ even when $m=1$. In the double and triple cases $N$ has degree $m$ and $m+1$, respectively, so $wN-D$ has degree $m+1$ and $m+2$. This includes the empty list $m=0$: no hyperbolic solution, a degree-one nonidentity translation in the double case, and degree two in the triple case. With $m=1$ the hyperbolic solutions are the attracting–repelling automorphisms. A degree-one elliptic automorphism with no boundary fixed point does not satisfy the hypotheses. The identity fixes the entire circle and has no finite list; degree-zero unimodular constants are not holomorphic maps into the open disc.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), §3.4, (3.89), printed p. 120, for the half-plane/disc coordinate, and Theorem 3.20, (3.94)–(3.96), printed pp. 121–122, for the Herglotz representation and its positivity convention. Classifying rational Herglotz functions vanishing at infinity at rate $O(1/|w|)$ and describing their zeros is posed as an exercise in Problem 3.26, printed p. 128. The fixed-point inverse classification, the free parameters, degrees and marked-point jet formulas are deductions here.
