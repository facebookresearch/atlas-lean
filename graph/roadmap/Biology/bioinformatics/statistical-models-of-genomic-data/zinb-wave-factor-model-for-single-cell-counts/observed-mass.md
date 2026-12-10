# Observed count mass given the cell type

The mass formula of Eq. (1) of the source for an
observed count `y` given the cell type, with overdispersion `φ`, mean `μ`, dropout intercept `γ₀`
and log-odds ratio `γ₁`:

`observedMass φ μ γ₀ γ₁ 0 = f_NB(0; μ, φ) + ∑_{x ≥ 1} σ(γ₀ + γ₁ x) f_NB(x; μ, φ)`,

`observedMass φ μ γ₀ γ₁ y = (1 - σ(γ₀ + γ₁ y)) f_NB(y; μ, φ)` for `y > 0`,

with `f_NB(x; μ, φ) = negBinomialReal φ μ x` and the series `dropoutMass φ μ γ₀ γ₁` (a `tsum`). It
is defined for all real `φ`, `μ`, `γ₀` and `γ₁`.

## Sources

- Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047.
