# Exists Unique landweber Discrepancy and tendsto

Unique discrepancy stopping and convergence of preconditioned Landweber iterates.

Assume `P.comp A` has finite-dimensional range and the same kernel as `A`. Both `P.comp A`
and `A.comp P` are positive, and the positive step size `h` times either operator norm is
less than `2`. The discrepancy factor satisfies `1 < C < 2`. The exact solution `y` of
`A y = f` and the initial point `u₀` both lie in the orthogonal complement of the kernel.
The proof uses the lower bound on `C`. The upper bound is retained from the source statement.

For each `δ > 0` and datum `g` with `‖f - g‖ ≤ δ` and initial residual above `C * δ`, there
is a unique discrepancy index. For any families of data and indices satisfying the noise bound,
initial residual condition, and discrepancy criterion eventually as `δ → 0⁺`, the stopped
iterates converge in norm to `y`. The convergence proof uses the noise bound and the
discrepancy criterion.
