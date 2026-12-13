# Order box step

**Order box step** (Tsitsiklis 1994, p. 195, Lemma 7 and its symmetric form). For finitely
many coordinates, let `x` follow the asynchronous update with a monotone map `F`. Along a path
`ω` on which the steps lie in `[0, 1]` and have divergent sums, every delayed index tends to
infinity (Assumption 1), and for every `δ > 0` the noise restarted at any late enough time stays
within `δ` of `0` in every coordinate, if `L ≤ x t ≤ U` for every `t ≥ T`, then for every late
enough `t`, `(L + F L) / 2 ≤ x t ≤ (U + F U) / 2`.
