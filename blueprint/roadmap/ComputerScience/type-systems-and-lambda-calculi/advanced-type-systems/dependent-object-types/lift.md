# Lift

Shifting de Bruijn indices in a type: `Ty.lift d c T` adds `d` to every free index
`i ≥ c` of `T` and leaves indices `i < c` unchanged. The cutoff goes up by one under
each `Ty.all` (in the codomain, not the domain). Used by `Typing.var` to bring a
looked-up type to the current scope.
