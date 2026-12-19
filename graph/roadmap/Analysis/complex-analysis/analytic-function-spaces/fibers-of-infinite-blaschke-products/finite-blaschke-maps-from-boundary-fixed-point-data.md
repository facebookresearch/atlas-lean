# Finite Blaschke maps from boundary fixed-point data

Fix a point $\tau$ on the unit circle. A finite Blaschke product is a unimodular constant times a finite product of factors $(z-a)/(1-\bar az)$ with $|a|<1$, its degree being the number of factors. Consider **nonidentity, nonconstant** finite Blaschke products $B$ fixing $\tau$ with multiplier $0<\delta=B'(\tau)\le1$. These rational maps extend across the circle, so at a boundary fixed point the angular derivative equals the ordinary derivative and is real and positive. Prescribe **all** the other boundary fixed points $\tau_1,\ldots,\tau_m$ (distinct and different from $\tau$) and their multipliers $\lambda_j$. The list may be empty. No interior normalizing value is imposed.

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

- [Blaschke factors](blaschke-factor.md)
- [Linear fractional and Möbius transformations](../../mobius-transformations/linear-fractional-transformation.md)
- [A Möbius map from the unit disk onto the upper half-plane](../../geometric-function-theory/bij-on-cayley-ball-upper-half-plane.md)

## Proof depends on

- [Schwarz–Pick lemma](../../geometric-function-theory/schwarz-pick-lemma/schwarz-pick.md)
- [Open mapping theorem for Riemann surfaces](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-open-mapping-one-dim.md)
- [Partial fraction decomposition over $\mathbb{R}$](../../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-real.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), §3.4, (3.89), printed p. 120, for the half-plane/disc coordinate, and Theorem 3.20, (3.94)–(3.96), printed pp. 121–122, for the Herglotz representation and its positivity convention, which the form of $G$ follows.

The main result is derived here.

## Expansion

A good expansion links:

- The logarithmic derivative of a finite Blaschke product on the unit circle, $\zeta B'(\zeta)/B(\zeta)=\sum_k(1-|a_k|^2)/|\zeta-a_k|^2$, so that $B'$ is real and positive at a boundary fixed point.
- Invariance of the multiplier and of the multiplicity of a fixed point under a holomorphic change of coordinate with nonzero derivative.
- Julia's inequality in the upper half-plane: a holomorphic self-map $F$ of the upper half-plane with $F(w)=w/\delta+O(1)$ as $w\to\infty$ satisfies $\operatorname{Im}F(w)\ge\operatorname{Im}w/\delta$.
- Rational Herglotz functions: a real rational function with positive imaginary part on the upper half-plane equals $Aw+C+\sum_j\beta_j/(t_j-w)$ with $A\ge0$, $C$ and the $t_j$ real and $\beta_j>0$ (a special case of the Herglotz representation, Teschl, Theorem 3.20).
- A rational map taking the open unit disc into itself and the unit circle into itself is a finite Blaschke product whose degree is its rational degree.
- Pages for the definitions of the multiplier and of the multiplicity of a fixed point of a holomorphic map.
