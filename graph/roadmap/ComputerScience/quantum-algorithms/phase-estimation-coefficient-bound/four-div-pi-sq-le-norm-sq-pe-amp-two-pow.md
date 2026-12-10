# Coefficient bound for `N = 2 ^ m`

For an offset `δ` with `0 < |δ|` and
`|δ| ≤ 1 / 2 ^ (m + 1)`, `4 / π ^ 2 ≤ ‖peAmp (2 ^ m) δ‖ ^ 2`. This is the inequality of
Cleve et al., equation (5.4), under the source's hypotheses on `δ`. The bound itself does not
need `0 < |δ|`: `four_div_pi_sq_le_normSq_peAmp` allows `δ = 0`.
