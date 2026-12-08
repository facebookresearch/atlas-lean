# Bounded quantifiers

`allBounds [φ₀, .., φₖ] t` is `∀α₀≤φ₀..αₖ≤φₖ. t`. The raw bounds
are nested as given, without shifting their indices: a bound variable of `φᵢ` refers to the
binders of the enclosing terms that are in scope at that position, the first `i` block binders
included.
