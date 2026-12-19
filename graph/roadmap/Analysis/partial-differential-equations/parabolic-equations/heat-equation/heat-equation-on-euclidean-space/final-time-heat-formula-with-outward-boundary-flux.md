# Heat-kernel representation on a bounded cylinder

Let $\Omega\subset\mathbb R^n$ be a bounded domain whose closure is a $C^2$ submanifold with $C^2$ boundary. Assume $\Omega=\operatorname{int}(\overline\Omega)$. Fix $T>0$ and let $u$ be $C^{2,1}$ on $[0,T]\times\overline\Omega$ (continuous spatial derivatives through order two and a continuous first time derivative up to the boundary). Suppose $u_t=\tfrac12\Delta_x u+f$ there. Fix an interior point $x\in\Omega$ and write

$$
K(s,y)=(2\pi(T-s))^{-n/2}\exp\!\left(-\frac{|x-y|^2}{2(T-s)}\right),\qquad 0\le s<T.
$$

With $dS_y$ the boundary surface measure and $\partial_{\nu_y}$ the spatial derivative in the outward unit normal at $y$, the value at the final time is

$$
\begin{aligned}
u(T,x)={}&\int_\Omega K(0,y)u(0,y)\,dy
+\int_0^T\!\int_\Omega K(s,y)f(s,y)\,dy\,ds\\
&+\tfrac12\int_0^T\!\int_{\partial\Omega}
\bigl(K(s,y)\,\partial_{\nu_y}u(s,y)-u(s,y)\,\partial_{\nu_y}K(s,y)\bigr)\,dS_y\,ds.
\end{aligned}
$$

## Depends on

- [Space-time cylinder](../../weak-solutions-of-parabolic-equations/cylinder.md)
- [Domain with `Cᵏ` boundary](../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md): use a regular domain, with $\Omega$ the interior of the manifold with boundary $\overline\Omega$.
- [The class `C^{2,1}(Ω̄ × (0, ∞))`](../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/is-c21.md): use the same derivative conditions on the finite interval $[0,T]$, with time written first.
- [Fundamental solution of the heat equation](../heat-kernel.md): $K(s,y)=\Phi((T-s)/2,x-y)$ for $s<T$.
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Is Outward Unit Normal](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Surface measure on the boundary](../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [The heat kernel solves the heat equation](../heat-kernel-has-deriv-at-time-eq-laplaci.md): with time $(T+\varepsilon-s)/2$, the kernel satisfies the backward equation with coefficient $1/2$.
- [Green's second identity](../../../../potential-theory/green-s-identities-and-green-s-functions/second-green-identity.md): put the regularized kernel first and the solution second to get $K_\varepsilon\partial_\nu u-u\partial_\nu K_\varepsilon$.
- [Derivative of a product of functions with values in a normed algebra](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): differentiate $K_\varepsilon(s,y)u(s,y)$ in time at fixed $y$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): apply before taking $\varepsilon\downarrow0$.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): interchange time and volume integration for the regularized product derivative.
- [The heat kernel is positive](../heat-kernel-pos.md)
- [The heat kernel has total mass one](../integral-heat-kernel.md): bound the source integral at each time and normalize the terminal average.
- [Mass and concentration of dilated integrable kernels](../../../../../MeasureTheory/integration/convolution/convolutions-with-radial-decreasing-kernels/mass-and-concentration-of-dilated-integrable-kernels.md): for the terminal term dilate the time-one Gaussian by $\sqrt{\varepsilon}$. The mass outside a fixed ball about the interior point tends to zero.
- [Lebesgue measure under an invertible affine map](../../../../../Probability/distributions/continuous/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md): the substitution $y\mapsto x-y$ preserves Lebesgue measure.
- [Smooth zero extension of the heat kernel off the spatial pole](smooth-zero-extension-of-the-heat-kernel-off-the-spatial-pole.md): the boundary stays away from $x$, so the extended kernel and its spatial gradient are continuous there up to the terminal time.
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): obtain uniform bounds on the compact cylinder and on the separated boundary range.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for the source first pass to the limit in space for each $s<T$, then in time. For the lateral term use uniform bounds on the boundary.

## Expansion

Identify the boundary measure with the surface integral in Green's identity and prove its finiteness using a finite cover by boundary charts. Check the outward normal and the time and space traces in the regularized identity. For the terminal average use continuity near $x$ and concentration away from $x$, without requiring the zero extension of the terminal data to be continuous at the boundary.

## Sources

- Bruce K. Driver, *Analysis Tools with Applications*, part 2, UC San Diego lecture notes, June 9, 2003, [§45.2, Theorem 45.10, (45.6), p. 955](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=177) and [the final regularized identity in its proof, p. 956](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=178), with [Green's second identity (43.2), p. 897](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=119). The boundary term printed in (45.6) has the opposite sign. On p. 956 the flux $u\partial_\nu K_\varepsilon-K_\varepsilon\partial_\nu u$ is on the same side as the terminal term. Solving for the latter reverses the sign of that flux. The endpoint factors of $u$ are evaluated at $T$ and $0$, respectively.

## Related topics

- [Parabolic boundary of a space-time cylinder](../parabolic-boundary.md)
