# Theorem 2 along one path

**Theorem 2 along one path** (Tsitsiklis 1994, proof of Theorem 2, pp. 193-195). For
finitely many coordinates, let `x` follow the asynchronous update with a monotone, continuous
map `F` whose only fixed point is `xstar` and with `F x - r ≤ F (x - r) ≤ F (x + r) ≤ F x + r`
for every `x` and `r > 0` (Assumption 4). Along a path `ω` on which the steps lie in `[0, 1]`
and have divergent sums, every delayed index tends to infinity, for every `δ > 0` the noise
restarted at any late enough time stays within `δ` of `0` in every coordinate, and the iterates
are bounded, `x(t)` converges to `xstar`.
