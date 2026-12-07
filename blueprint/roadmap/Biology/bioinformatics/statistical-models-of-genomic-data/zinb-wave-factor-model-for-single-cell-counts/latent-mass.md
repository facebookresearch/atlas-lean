# Joint mass of the true count and the dropout indicator

In the source's model, for one gene
in one cell of a known cell type, the true count `X` is negative binomial with overdispersion
(size) `φ` and mean `μ`, and given `X = x` the dropout indicator `Z` is Bernoulli with probability
`p(x) = σ(γ₀ + γ₁ x)` (`dropoutProb γ₀ γ₁ x`). With `z = true` for a dropout (`Z = 1`) and
`z = false` for none (`Z = 0`), the formula is `f_NB(x; μ, φ) p(x)` at `(x, true)` and
`f_NB(x; μ, φ) (1 - p(x))` at `(x, false)`, where `f_NB(x; μ, φ) = negBinomialReal φ μ x`. It is
defined for all real `φ`, `μ`, `γ₀` and `γ₁`; the model takes `φ > 0` and `μ ≥ 0`.

## Sources

- Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq model”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047.
