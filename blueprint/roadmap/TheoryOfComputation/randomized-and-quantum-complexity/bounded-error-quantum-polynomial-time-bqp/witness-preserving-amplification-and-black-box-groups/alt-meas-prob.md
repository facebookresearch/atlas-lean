# Branch weight of alternating measurement outcomes

For matrices `P` and `D`, a vector
`φ₀` on `N` qubits and an outcome sequence `y` of length `n`, this is the squared norm of the
branch vector `altMeasChain P D y φ₀`, with `P` applied first: an unnormalised branch weight.
It is the Born-rule probability of observing `y` when alternately measuring `{P, 1 - P}` and
`{D, 1 - D}`, starting from `φ₀`, only when `φ₀` is a unit vector and `P` and `D` are
orthogonal projectors.
