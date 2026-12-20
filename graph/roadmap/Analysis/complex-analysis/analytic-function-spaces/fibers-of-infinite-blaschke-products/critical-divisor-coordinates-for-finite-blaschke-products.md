# Critical-divisor coordinates for finite Blaschke products

Let $m\ge0$. Write $\mathcal P_m$ for the open set of monic degree-$m$ polynomials whose roots are in the open unit disc $\mathbb D$, using their $m$ nonleading complex coefficients as coordinates. Repeated roots are allowed. Associate to $P\in\mathcal P_m$ the degree-$(m+1)$ finite Blaschke product

$$P^*(z)=z^m\overline{P(1/\bar z)},\qquad B_P(z)=\frac{P^*(1)}{P(1)}\frac{zP(z)}{P^*(z)},$$

where $P^*$ means the polynomial with reversed conjugate coefficients, also at zero. This parametrizes the products with $B_P(0)=0$ and $B_P(1)=1$: one zero at the origin is marked and the roots of $P$ give all remaining zeros. Let $\Phi_m(P)$ be the monic polynomial of the **interior critical points** of $B_P$, with their multiplicities as zeros of $B_P'$, not their critical values.

The classical prescribed-critical-point assertion says that each multiset of $m$ points of $\mathbb D$ occurs for exactly one such normalized map. In fact $\Phi_m:\mathcal P_m\to\mathcal P_m$ is a **real-analytic diffeomorphism**, including at multiple zeros and multiple critical points. This is a statement in polynomial coefficients, not about differentiably ordering individual roots.

On the compact coefficient body $\overline{\mathcal P_m}$ of monic polynomials with roots in the **closed** disc the map extends to a homeomorphism. Its boundary rule is explicit: write $P=P_{\rm in}P_{\partial}$ with monic factors collecting precisely the interior and boundary roots. If $d=\deg P_{\rm in}$ then

$$\overline\Phi_m(P)=\Phi_d(P_{\rm in})P_{\partial}.$$

Thus the critical points lost at the boundary escape at the very same sites, with the same multiplicities, as the lost unmarked zeros. This rule is for the coefficient coordinates; it does not assert that the normalizing phase $P^*(1)/P(1)$ has a limit when a zero approaches the marked point $1$.

## Depends on

- [Blaschke products](blaschke-product.md): the finite products, with the zero at the origin marked and the normalization $B(1)=1$.
- [Blaschke factors](blaschke-factor.md): the factors of $B_P$, one for each root of $P$.
- [Multiplicity of a root of $f = w$](../../entire-functions/tur-n-s-three-value-problem/root-mult.md): the multiplicities of the zeros of $B_P'$ and of the roots of $P$.

## Proof depends on

- [Argument principle on a piecewise-smooth Jordan contour](../../cauchy-theory/argument-principle/argument-principle-on-a-piecewise-smooth-jordan-contour.md): counts the interior critical points.
- [Circle integrals of functions with simple poles](../../cauchy-theory/residue-theorem/circle-integral-eq-sum-residue-of-simple.md): power sums of the critical points as contour integrals.
- [Newton’s identities for elementary polynomials and power sums](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/newton-identities.md): passes from power sums to the coefficients of $\Phi_m(P)$.
- [Weak maximum principle for nondivergence-form uniformly elliptic operators](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/weak-maximum-principle-for-nondivergence-elliptic.md): the maximum principle on the positivity set, for metric and infinitesimal rigidity.
- [Inverse function theorem](../../../calculus-in-normed-spaces/inverse-function-theorem.md): the local real-analytic inverse.
- [Rouché's theorem on a disc](../../cauchy-theory/rouch-s-theorem/rouche-closed-ball.md): convergence of critical points, with multiplicities, near interior and boundary roots.
- [Roots of a polynomial depend continuously on its coefficients](../../zeros-of-polynomials/roots-of-a-polynomial-depend-continuously-on-its-coefficients.md): continuity of the root multisets used in the boundary extension.

## Expansion

A good expansion links pages for:

- The boundary derivative of a finite Blaschke product, $zB'(z)/B(z)=1+\sum_a(1-|a|^2)/|z-a|^2$ on the unit circle, and the resulting count of $m$ interior critical points for degree $m+1$.
- The curvature equation $\Delta\log\lambda_B=4\lambda_B^2$ for the hyperbolic density $\lambda_B=|B'|/(1-|B|^2)$ of a holomorphic self-map of the disc.
- The real-analytic inverse function theorem.
- Proper local homeomorphisms between connected manifolds are covering maps, and a connected covering of a simply connected space is a homeomorphism.
- A continuous bijection from a compact space to a Hausdorff space is a homeomorphism.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=29), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.3, Example 1.4.6, (1.4.13), and Example 1.4.7, (1.4.14)–(1.4.15), printed p. 19, for the Laplace and Cauchy–Riemann equations and the harmonicity of the components of a holomorphic function; §6.4.2, (6.4.14), printed p. 229, for the disc Poisson kernel. The main result is derived here.
