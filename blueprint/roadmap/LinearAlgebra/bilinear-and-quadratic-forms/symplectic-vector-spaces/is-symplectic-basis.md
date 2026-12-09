# Is Symplectic Basis

A basis `b` of `M` indexed by `ι ⊕ ι` is a *symplectic basis* for the bilinear form `B` if,
writing `eᵢ = b (inl i)` and `fᵢ = b (inr i)`, we have `B eᵢ eⱼ = 0` and `B fᵢ fⱼ = 0` for all
`i, j`, `B eᵢ fᵢ = 1` for all `i`, and `B eᵢ fⱼ = 0` for all `i ≠ j`.

The predicate is meant for alternating forms: it says nothing about the values `B fᵢ eⱼ`, so for
instance the symmetric form of a hyperbolic plane, with `B e f = B f e = 1` and
`B e e = B f f = 0`, also satisfies it. For an alternating form, `B fᵢ eⱼ = -δᵢⱼ` follows
(`inr_inl_self`, `inr_inl_of_ne`).
