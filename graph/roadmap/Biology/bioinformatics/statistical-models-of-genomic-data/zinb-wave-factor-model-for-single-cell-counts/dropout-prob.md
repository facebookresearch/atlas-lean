# Logistic dropout probability

In the source's model, a true count `x` of a gene in a cell
of a batch drops out, that is, is recorded as zero, with probability `p(x) = σ(γ₀ + γ₁ x)`: the
logistic function `σ(t) = 1 / (1 + e^{-t})` (`Real.sigmoid`) of a linear function of `x` with a
batch-specific intercept `γ₀` and log-odds ratio `γ₁`. Every real `γ₀` and `γ₁` is allowed, and
the count `x` is a natural number, cast to `ℝ`.

## Sources

- Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq model”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047.
