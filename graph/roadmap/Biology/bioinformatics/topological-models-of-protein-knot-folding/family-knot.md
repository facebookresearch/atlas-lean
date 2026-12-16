# Family knot

For any integer family `family e a b`, if `x ∈ family e a b` has tabulated lookup
`x.knot = some k`, then every `y ∈ family e a b` satisfies `y.knot = some k` and
`y.mirror.knot = some k.mirror`. Here `Configuration.knot` looks up Table 1 by orbit key, so these
labels come from Table 1 by construction and are extrapolated outside the census rather than proved
by ambient isotopy.
