# Collapsed joint probability

`ReadData.collapsedLik` times `consistencyPrior E γ`: the
joint probability of the reads, `Z` and `E` given `γ` once `α` and every `β d` are integrated out
(`lintegral_jointWeight`). The source's joint probability also has the `Beta(a, b)` density of `γ`
as a factor, which does not depend on `Z` or `E`.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the display that integrates out `τ`.
