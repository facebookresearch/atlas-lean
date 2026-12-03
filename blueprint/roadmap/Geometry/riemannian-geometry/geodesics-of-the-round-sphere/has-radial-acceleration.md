# Has Radial Acceleration

A curve in `EuclideanSpace ℝ (Fin (n + 1))` *has radial acceleration* if at every time its
second derivative is a multiple of its position vector, equivalently orthogonal to
`tangentSubspace (γ t)`. Background, not proved here: for a twice-differentiable curve on a sphere
centred at the origin this is the extrinsic form of the geodesic equation (see the module overview).
Since `deriv` is `0` where a function is not differentiable, the outer derivative defaults to `0`,
and the condition holds trivially, at every time where the derivative function `deriv γ` is not
differentiable; nondifferentiability of `γ` itself does not force this.
