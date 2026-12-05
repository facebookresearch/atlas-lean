# Ctx

Contexts of `D_{<:}`: lists of types whose head is the most recent binding. Extending
`Γ` by `x : S` is `S :: Γ`; since bindings are positional, duplicate names are
impossible. `Γ(x)` is the partial lookup `Ctx.lookup`.
