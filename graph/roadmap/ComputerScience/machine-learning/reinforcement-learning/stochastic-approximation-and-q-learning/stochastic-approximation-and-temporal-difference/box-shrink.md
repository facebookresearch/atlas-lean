# Box-shrinking step

**Box-shrinking step** (Tsitsiklis 1994, proof of Theorem 3, pp. 195-196). For finitely many
coordinates, let `x` follow the asynchronous update, with positive weights `v`, `β > 0` and
`‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y`. Along a path `ω` on which the steps lie in
`[0, 1]` and have divergent sums, every delayed index `τ i j t` tends to infinity
(Assumption 1), and for every `δ > 0` the noise restarted at any late enough time stays within
`δ` of `0` in every coordinate, let `ε > 0`, `D > 0` and `‖x(t) - xstar‖_v ≤ D` for every
`t ≥ T`. Then `‖x(t) - xstar‖_v ≤ β (1 + 2ε) D` for every late enough `t`.
