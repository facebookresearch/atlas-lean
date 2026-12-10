# Endomorphisms of invertible sheaves are base scalars

Let `f : X ⟶ Spec R` be a morphism
of schemes for which the map from `R` to the global sections of the structure sheaf of `X` that
`f` induces is bijective. Then every endomorphism `σ` of an invertible sheaf `M` on `X` is the
action of a unique scalar `c : R`: the component at `M` of `SchemeModuleLinear.baseScalar` for
the `R`-scheme `Over.mk f`, which multiplies each section over an open `U` by the restriction to
`U` of the global function that `f` gives `c`.
