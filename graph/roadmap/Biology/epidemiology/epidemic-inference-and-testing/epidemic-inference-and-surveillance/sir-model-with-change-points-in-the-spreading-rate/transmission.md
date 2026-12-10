# Transmission

The joined spreading rate
`rates 0 + ∑_{i < n} (rates (i + 1) - rates i) * ramp (times i) (durations i) t`: for
`durations i > 0`, each change moves the rate from `rates i` to `rates (i + 1)` over a window of
length `durations i` centred at `times i`, and changes whose windows overlap are added.
