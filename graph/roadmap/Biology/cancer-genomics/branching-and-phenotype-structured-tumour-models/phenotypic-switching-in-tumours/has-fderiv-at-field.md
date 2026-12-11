# Derivative of the right-hand side

For constant doses `u, v` and a state `x` with
`N₁, N₂, K > 0`, the map `y ↦ f(u, v, y)` (`f = Params.field`) is differentiable at `x` with
derivative the linear map of the matrix `Params.jacobian u v x`.
