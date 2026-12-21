# Lemma 6, lower comparison

**Lemma 6, lower comparison** (Tsitsiklis 1994, p. 195, "symmetrical argument"). Let `x`
follow the asynchronous update with a monotone map `F` and steps in `[0, 1]` along the path `ω`.
If `L ≤ x t₀` and every state read at a time `t₀ + n` is at least `L`, then at every time
`t₀ + n` each coordinate is at least `F L i + (L i - F L i) ∏ s < n, (1 - α i (t₀ + s))` plus the
noise restarted at `t₀`.
