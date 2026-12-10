# Closest time

One finite-state deterministic machine decides CLOSEST on every word within
`poly(|w|) * (d+2)^(c*(d+1))` steps, for a constant `c` and the encoded radius `d`.
The shifts include `d = 0,1` without changing the `O*(d^{O(d)})` bound. Unlike a
decision kernel this assertion puts no polynomial-in-`d` bound on any reduced input.
