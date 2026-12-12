# Joint law of the true count and the dropout indicator

The sum of point masses
`∑_{(x, z)} ENNReal.ofReal (latentMass φ μ γ₀ γ₁ (x, z)) • δ_{(x, z)}` over `ℕ × Bool`, where
`δ_{(x, z)}` is the Dirac measure at `(x, z)` and `ENNReal.ofReal` reads a negative value of the
formula as `0`. It is defined for all real `φ`, `μ`, `γ₀` and `γ₁`.

## Sources

- Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq model”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047.
