# Two-compartment biphasic decay model: biphasic form

For apparent parameters
`q = (a, b, c, d, h)`, a measured input `υ` and a time `t`, the value
`d (c e^{-a t} + (1 - c) e^{-b t}) + ∫₀ᵗ (h e^{-a (t - s)} + (1 - h) e^{-b (t - s)}) υ(s) ds`,
with Lean's interval integral, which is `0` when the integrand is not integrable.

## Sources

- A. F. Brouwer et al., Environmental Science & Technology 51(4) (2017), 2186–2196, Eqs. (5) and (6).
