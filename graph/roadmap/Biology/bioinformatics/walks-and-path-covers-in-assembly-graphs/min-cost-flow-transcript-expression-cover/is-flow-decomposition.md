# Flow decomposition (Definition 2)

A list `D` of pairs `(Wᵢ, wᵢ)` is a flow
decomposition of `N` of size `D.length` when every `Wᵢ` satisfies `N.IsWalk Wᵢ`, every weight
satisfies `0 < wᵢ`, and `∑ᵢ wᵢ * Wᵢ.count e = N.f e` for every edge `e ∈ N.E`, where
`Wᵢ.count e` is the number of times `Wᵢ` traverses `e`.

## Sources

- Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 2.2, Definition 2.
