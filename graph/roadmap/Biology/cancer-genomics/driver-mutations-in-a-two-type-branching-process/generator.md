# Generator of the biased voter model

**Generator of the biased voter model** over a finite set of sites `F`, applied to
`f : Set (Site w) → ℝ`: with `r_ξ(y)` the division rate (`divisionRate`), `d = degree w` and
`ξ^{y→x} = replaceSite ξ y x`,

`L f(ξ) = ∑_{x ∈ F} ∑_{y ∈ 𝒩(x)} (r_ξ(y) / d) (f(ξ^{y→x}) - f(ξ))`.

## Sources

- Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2.
