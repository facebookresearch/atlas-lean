# Rounded constant

The result is the outward enclosure `[rd q, ru q]`,
failing when `|q| > maxFloat p qmax`. Under `1 ≤ p` and `qmin ≤ qmax` it is
the singleton `{q}` exactly when `q` is representable; at an empty format it
still returns `[rd q, ru q]` for `|q| ≤ maxFloat p qmax` (e.g. the singleton
`2` for `constF 3 1 0 2`), with no representable endpoint.
