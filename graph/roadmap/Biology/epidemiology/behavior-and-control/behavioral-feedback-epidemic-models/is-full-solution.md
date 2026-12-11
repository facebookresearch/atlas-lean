# Solution of the full adaptive-contact-rate SIR model in slow time

For responses `g` and
`h`, an infection coefficient `c`, a removal rate `γ`, an adaptation speed `α`, a perception
parameter `u`, a time-scale ratio `ε` and a horizon `T`, the functions `(S, I, β)` satisfy
`S' = -c β S I`, `I' = (c S β - γ) I / ε` and `β' = -α (g(β) - h(u I)) / ε` at every
`τ ∈ [0, T]`, with derivatives within `[0, T]` (one-sided at the ends); the quotients by `ε`
follow `x / 0 = 0`. Here `S`, `c` and `τ` are rescaled: for the number of susceptibles `S₀`, the
infection coefficient `c₀` and the time `t` of the original model, `S = ε S₀`, `c = c₀ / ε` and
`τ = ε t`.

## Sources

- Al-Radhawi, Sadeghi and Sontag, arXiv:2103.08488v2, Section II.B, (1)–(5), and Section III.C, (8), whose first equation is printed without its minus sign.
