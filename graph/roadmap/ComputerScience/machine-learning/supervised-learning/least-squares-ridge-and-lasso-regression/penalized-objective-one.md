# The ridge objective is a penalized objective

For a real matrix `X` with `m` rows and
columns indexed by a finite type `ι`, responses `y : Fin m → ℝ`, a real number $\lambda$ and a
vector `θ : ι → ℝ`, the penalized objective with the identity matrix as penalty is the ridge
objective $\|y - X \theta\|^2 + \lambda \|\theta\|^2$.

## Sources

- derived here.
