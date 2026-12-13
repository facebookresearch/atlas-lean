# Pure second derivatives under a biholomorphic coordinate change

Let $f:V\to V'$ be a biholomorphism between domains in $\mathbb C^n$, and let $r:V'\to\mathbb R$ be smooth with nowhere-vanishing real differential. For a function of coordinates $z_j=x_j+iy_j$, use $\partial_{z_j}=(\partial_{x_j}-i\partial_{y_j})/2$. Write $P_r=(\partial_{\zeta_j}\partial_{\zeta_k}r)_{jk}$ in the target coordinates $\zeta$, and define $P_{r\circ f}$ and $P_{f_m}$ by the same unbarred derivatives in the source coordinates. If $J_{mj}=\partial_{z_j} f_m$, then at every $z\in V$,

$$P_{r\circ f}(z)=J(z)^{\mathsf T}P_r(f(z))J(z)+\sum_{m=1}^n (\partial_{\zeta_m}r)(f(z))\,P_{f_m}(z).$$

The transpose is not a conjugate transpose. At a given point the pure second-derivative matrix of $r$ in local biholomorphic coordinates can be prescribed as any complex symmetric matrix, in particular as zero. This prescription is at the point, not throughout a neighborhood.

## Depends on

- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): the unbarred coordinate derivative uses the opposite sign on the imaginary-direction term from the barred derivative.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the nonzero differential of the real function is taken over the real scalars; the Jacobian of the holomorphic coordinate change is complex-linear.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness of the real function refers to derivatives in the underlying real coordinates.
- [Analytic On Nhd iff differentiable On of finite Dimensional](../holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-iff-differentiable-on-of.md): a biholomorphism and its inverse are holomorphic on their respective open domains.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): apply the real chain rule and take the unbarred Wirtinger combinations. The first derivative of the composite is $\sum_m (r_{\zeta_m}\circ f)\,\partial_{z_k} f_m$. Differentiating the two factors separately gives the two displayed terms.
- [Bar Deriv Along eq zero of differentiable At](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-eq-zero-of-differentiabl.md): the barred derivative of each $f_m$ vanishes; equivalently the unbarred derivative of $\overline{f_m}$ vanishes. No derivative in a barred target variable contributes.
- [Derivative of a polynomial function via formal partial derivatives](../../../approximation-theory/polynomial-approximation-with-derivatives-in-sev/has-fderiv-at-mv-polynomial-eval.md): translate the chosen point to zero. For real $r$ with $dr(0)\ne0$, some $c=\partial_{\zeta_m}r(0)$ is nonzero. To get the symmetric matrix $S$, add $z^{\mathsf T}(S-P_r(0))z/(2c)$ to the $m$-th component of the identity coordinate map. This leaves $J(0)=I$ and contributes exactly $S-P_r(0)$ in the second term.
- [Inverse function theorem](../../../calculus-in-normed-spaces/inverse-function-theorem.md): the quadratic adjustment has invertible derivative at the origin, hence a smooth local inverse. Its real differential is the inverse of the complex-linear differential of the coordinate map and is therefore complex-linear, so the inverse is holomorphic.

## Related topics

- [Complex Hessian](../complex-hessian/complex-hessian.md): the complex Hessian used for the Levi form has one barred and one unbarred index, unlike the pure block here.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=71), v4.5 (December 9, 2026), §2.3, setup on p. 70 and the nonmixed chain rule and pointwise coordinate freedom on p. 71, before Exercise 2.3.12. Finding coordinates that kill the pure terms is posed as an exercise in Exercise 2.3.12.
