# Nonlinear Perron–Frobenius theorem for homogeneous concave maps

Let `ι` be a finite set
with at least two elements, and `F` a map of `ι → ℝ` that maps the nonnegative cone into itself,
is positively homogeneous of degree one, concave and continuous on the cone, and satisfies
condition C2. Then `F z = μ • z` for some `z` with positive entries and `∑ i, z i ^ 2 = 1` and
some `μ > 0`; every eigenvector `w ≠ 0` of `F` in the cone, `F w = ν • w`, has `ν = μ` and
`w = t • z` for some `t > 0`; and for every `c > 0` and every `z₀` with positive entries, the
shifted normalized power iteration `z (k + 1) = (F (z k) + c • z k) / ‖F (z k) + c • z k‖₂`,
`z 0 = z₀`, converges to `z`.

## Sources

- F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, IEEE Transactions on Network Science and Engineering 6 (2019), Theorem 4, which states it without the continuity hypothesis and without the dimension hypothesis, and gives convergence from every nonzero start in the cone. Its positive eigenvalue fails in dimension one, where `F = 0` satisfies every other hypothesis.
