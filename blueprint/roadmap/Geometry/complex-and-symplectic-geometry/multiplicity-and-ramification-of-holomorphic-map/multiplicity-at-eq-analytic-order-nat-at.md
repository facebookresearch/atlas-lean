# Chart independence of the multiplicity

Let `X` and `Y` be one-dimensional complex manifolds
(`ChartedSpace ℂ` with `IsManifold 𝓘(ℂ) 1`), and let `f : X → Y` be holomorphic at every point near
`p`. For any charts `e` of the maximal atlas of `X` with `p ∈ e.source` and `e'` of the maximal
atlas of `Y` with `f p ∈ e'.source`, `multiplicityAt f p` is `analyticOrderNatAt` at `e p` of
`z ↦ G z - G (e p)`, where `G = e' ∘ f ∘ e.symm`. In particular, when `f` is constant near `p` the
order is `⊤` and the multiplicity is `0`.
