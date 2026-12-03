# Susceptible fraction `h` on the capacity line of the behavioral-feedback SIR model

For a
capacity `ȳ` (the argument `ybar`) and a state `(x, y)`, `h(x, y)` is the susceptible fraction
on the capacity line `y = ȳ` at the same level of the invariant: the value at `ψ(x, y)` of
`Function.invFunOn` of `ψ(·, ȳ)` on `(x̄, 1 - ȳ]`, where `ψ = invariant b a γ` and
`x̄ = susceptibleAtThreshold b a γ ybar`, that is a point `h` of `(x̄, 1 - ȳ]` with
`ψ(h, ȳ) = ψ(x, y)` whenever one exists (an unspecified real number otherwise).
