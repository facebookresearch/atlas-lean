# Ramp

`ramp c Δ t = max 0 (min 1 ((t - (c - Δ / 2)) / Δ))`: for `Δ > 0` it is `0` up to `c - Δ / 2`,
rises linearly to `1` at `c + Δ / 2` and stays `1`; with `x / 0 = 0` it is `0` everywhere when
`Δ = 0`.
