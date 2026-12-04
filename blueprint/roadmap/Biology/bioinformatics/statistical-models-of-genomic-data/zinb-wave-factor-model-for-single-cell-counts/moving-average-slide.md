# Moving Average slide

Put `s = t − h` with `h = ⌊(w − 1)/2⌋`. If the windows at `t` and `t + 1` are both full
(`0 < w`, `h ≤ t`, `s + w + 1 ≤ n`), their means satisfy
`A(t + 1) − A(t) = (z(s + w) − z(s)) / w`: rank `s` leaves and rank `s + w` enters.
