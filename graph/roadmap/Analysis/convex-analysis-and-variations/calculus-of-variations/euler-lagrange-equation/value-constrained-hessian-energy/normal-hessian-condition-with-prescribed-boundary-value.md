# Normal Hessian condition with prescribed boundary value

Let $u$ be smooth up to the boundary of a smooth bounded domain and stationary for the squared Hessian energy under smooth variations vanishing on the prescribed patch and supported away from the rest of the boundary. On a relatively open smooth patch $\Gamma$ suppose the value of $u$ is prescribed, but its normal derivative is free. Then the additional boundary condition is

$$\nu^{\mathsf T}(D^2u)\nu=\sum_{i,j=1}^n \nu_i\nu_j\partial_i\partial_j u=0\qquad\text{on }\Gamma.$$

It is a contraction of the **ambient** Hessian with the unit normal twice; no flatness of the patch is required.

## Depends on

- [Squared Hessian energy of a scalar field](squared-hessian-energy-of-a-scalar-field.md)
- [Is Outward Unit Normal](../../../../../Biology/population-dynamics/species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md): the double contraction is unchanged if the normal orientation is reversed.
- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)

## Proof depends on

- [Boundary pairing for a biharmonic field](boundary-pairing-for-a-biharmonic-stationary-field.md): for a trace-zero variation, only the first term survives; its gradient is normal on the patch.
- [Has Smooth Boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md): in a defining-function chart use the defining function times a smooth localized factor as the variation; its normal derivative on the patch is that factor times a nonvanishing smooth coefficient.
- [Extension lemma for smooth functions](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): take a squared cutoff supported in the patch and equal to one near a point where the normal Hessian would have fixed strict sign.
- [Integral of a compactly supported top form](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md): surface integration in the boundary chart detects a nonzero fixed-sign component.
- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): differentiate the zero trace along boundary curves to eliminate all tangent derivatives.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=326), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.5, Example 10.4.6(b), value data from (10.4.32), boundary pairing (10.4.35) and the resulting (10.4.36), p. 316; smooth variation convention (10.3.2)–(10.3.3), p. 307.
