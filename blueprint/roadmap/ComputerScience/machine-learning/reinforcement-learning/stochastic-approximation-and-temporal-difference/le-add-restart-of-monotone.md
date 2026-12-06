# Lemma 6, upper comparison

**Lemma 6, upper comparison** (Tsitsiklis 1994, p. 194, eqs. (20)-(21)). Let `x` follow the
asynchronous update with a monotone map `F` and steps in `[0, 1]` along the path `ω`. If
`x t₀ ≤ U` and every state read at a time `t₀ + n` is at most `U`, then at every time `t₀ + n`
each coordinate is at most the comparison process `X(n) = F U i + (U i - F U i) ∏ s < n,
(1 - α i (t₀ + s))` (eq. (21) from `X(0) = U i`) plus the noise restarted at `t₀`.
