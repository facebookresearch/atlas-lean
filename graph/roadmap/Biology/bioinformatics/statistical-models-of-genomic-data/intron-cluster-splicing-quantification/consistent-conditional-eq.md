# Full conditional of a consistency indicator

If `λ_j > 0` for every `j`,
`h_{i,j}^{(d)} ≥ 0` for all `d`, `i`, `j`, the generating probability of the reads under the
origins `Z` is nonzero and `0 < γ < 1`, then for indicators `E` and a sample `d`, the
probability that `E_d = 1` given everything else is `o / (1 + o)` with
`o = ReadData.consistentOdds λ Z E d γ`: `E_d` is Bernoulli with odds `o`.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, (2.3), with the odds corrected as stated at `ReadData.consistentOdds`.
