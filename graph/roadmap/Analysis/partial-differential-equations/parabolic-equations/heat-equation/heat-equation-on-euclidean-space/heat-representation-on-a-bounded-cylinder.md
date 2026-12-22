# Heat-kernel representation on a bounded cylinder

Let $\Omega\subset\mathbb R^n$ be a bounded domain whose closure is a $C^2$ submanifold with $C^2$ boundary. Fix $T>0$ and let $u$ be $C^{2,1}$ on $[0,T]\times\overline\Omega$ (continuous spatial derivatives through order two and a continuous first time derivative up to the boundary). Suppose $u_t=\tfrac12\Delta_x u+f$ there. Fix an interior point $x\in\Omega$ and write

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
- [Domain with $C^k$ boundary](../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [The class $C^{2,1}(\overline{\Omega}\times(0,\infty))$](../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/is-c21.md)
- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Is Outward Unit Normal](../../../../../Biology/population-dynamics/species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Surface measure on the boundary](../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [The heat kernel solves the heat equation](../heat-kernel-has-deriv-at-time-eq-laplaci.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Attach Green’s second identity (Driver, Chapter 43, (43.2), p. 897) and the interior approximate-identity limit of the regularized terminal integral (§45.2, proof of Theorem 45.10, p. 956).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §45.2, Theorem 45.10, (45.6), p. 955, and the integrated identity with the regularized kernel in its proof, p. 956; Chapter 43, (43.2), p. 897 (outward normal). Theorem 45.10 prints (45.6) with the boundary term $+\tfrac12\int_0^T\!\int_{\partial\Omega}\bigl(\frac{\partial p_{T-t}}{\partial n_y}(x-y)\,u(t,y)-p_{T-t}(x-y)\,\frac{\partial u}{\partial n}(y)\bigr)\,d\sigma(y)\,dt$, where $p_{T-t}(x-y)=K(t,y)$, $\partial/\partial n=\partial_\nu$ and $d\sigma=dS$, the opposite sign to the formula above; the sign above follows the integrated identity with the regularized kernel in its proof, p. 956.

## Related topics

- [Parabolic boundary of a space-time cylinder](../parabolic-boundary.md)
