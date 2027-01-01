# Retarded potential for the forced three-dimensional wave equation

On $L^2(\mathbb R^3)$ let $A=\sqrt{-\Delta}$, the operator that multiplies by $|\xi|$ in spatial Fourier variables. Suppose the forcing $F(t)$ belongs to the domain of $A$ for each $t\ge0$ and is continuous in the norm $h\mapsto\|h\|_2+\|Ah\|_2$. A solution of $u_{tt}=\Delta_xu+F$ with $u(0)=u_t(0)=0$ is given by

$$
 u(t,x)=\frac{1}{4\pi}\int_{|y-x|<t}\frac{F(t-|y-x|,y)}{|y-x|}\,dy.
$$

For each $t>0$ the formula identifies $u(t)$ as an element of $L^2(\mathbb R^3)$, so equality is for almost every $x$.

## Depends on

- [Euclidean three-space](../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Plancherel inner-product identity on $L^2$](../../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Wave propagators as spherical means in three dimensions](wave-propagators-as-spherical-means-in-three-dimensions.md)
- [Change of variables to spherical coordinates](../../../../real-functions/multivariable-calculus/integration-in-several-variables/integral-comp-spherical-symm.md)
- [Duhamel formula for a forced wave equation in Hilbert space](../wave-evolution-by-spectral-square-roots/duhamel-formula-for-the-forced-abstract-wave-equation.md)

## Expansion

- Prove that $\int_0^t \tau\, (M_\tau F(t-\tau))(x)\, d\tau = \frac{1}{4\pi}\int_{|y-x|<t} \frac{F(t-|y-x|, y)}{|y-x|}\, dy$ for almost every $x$ (Driver, 2003, §47.3, (47.9), p. 980).

## Sources

- B. K. Driver, [*Analysis Tools with Applications*, Part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=201), UCSD lecture notes, June 9, 2003, §47.3, (47.9), pp. 979–980; §46.2, Theorem 46.5, pp. 971–972 (graph-norm hypothesis); (47.2)–(47.4), p. 973 (spatial Fourier representation).
