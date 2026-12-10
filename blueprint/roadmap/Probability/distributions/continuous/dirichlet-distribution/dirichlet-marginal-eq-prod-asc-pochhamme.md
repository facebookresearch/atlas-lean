# Rising-factorial form of the marginal likelihood

If `ι` is nonempty and `αᵢ > 0` for
every category `i`, then `dirichletMarginal α c = ∏ᵢ αᵢ⁽ᶜⁱ⁾ / (∑ᵢ αᵢ)⁽ⁿ⁾`, where
`n = ∑ᵢ cᵢ` and `a⁽ᵐ⁾ = a (a + 1) ⋯ (a + m - 1)` is the rising factorial (`ascPochhammer`).

## Sources

- L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633, <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model", equation (2), rewritten with `Γ(a + m) = a⁽ᵐ⁾ Γ(a)`.
