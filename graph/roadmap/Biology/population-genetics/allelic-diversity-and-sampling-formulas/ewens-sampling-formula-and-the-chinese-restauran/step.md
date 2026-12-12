# Step

One step of the **Ewens–Pitman urn** on allelic partitions, with parameters `α` and `θ`
(the sequential rule of Bercu and Favaro 2024, Appendix A, on block sizes): the probability of
moving from the partition `π` of `k`, with `K = π.parts.card` blocks of which
`π.parts.count j` have size `j`, to the partition `π'` of `k + 1`. The next element starts a
new block (target parts `1 ::ₘ π.parts`) with probability `(θ + α K) / (θ + k)` if `k ≥ 1`, and
with probability `1` if `k = 0`; it joins one of the `π.parts.count j` blocks of size `j`
(target parts `(j + 1) ::ₘ π.parts.erase j`) with probability
`π.parts.count j * (j - α) / (θ + k)`. For `0 ≤ α < 1` and `θ > -α` these numbers are
nonnegative and sum to one over the partitions `π'` of `k + 1` (`step_nonneg`, `sum_step`).
