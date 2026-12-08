# Grad Within

First spatial partial derivative within `closure Ω`: the `i`-th component of
`fderivWithin` on `closure Ω`. On the open set `Ω` it agrees with `partialDeriv`
for differentiable slices; at boundary points it is the one-sided derivative.
Its value is `0` in direction `e i` when not differentiable within.
