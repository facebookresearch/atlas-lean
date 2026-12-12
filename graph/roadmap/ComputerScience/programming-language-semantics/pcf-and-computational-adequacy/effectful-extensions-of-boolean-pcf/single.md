# Single

The substitution of `N` for the variable `0` that removes that binder: it sends `0` to `N` and
`i + 1` to `var i`. So `subst (single V) M` is $[V/x]M$ for the body `M` of $\lambda x.M$.
