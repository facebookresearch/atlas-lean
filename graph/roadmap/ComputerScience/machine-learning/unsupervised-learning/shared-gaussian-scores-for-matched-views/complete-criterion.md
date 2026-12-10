# Penalized complete-data log likelihood

Up to constants independent of the
parameters, for `n` columns, residuals `E = X − WZ`, positive variances `ψᵢ`, and `λ ≥ 0`, its
value is

`−½ [n ∑ᵢ log ψᵢ + ∑ⱼ (∑ᵢ Eᵢⱼ²/ψᵢ + ∑ₖ Zₖⱼ²)] − λ ∑ᵢₖ |Wᵢₖ|`.

The penalty is subtracted once for the whole array. Setting `λ = 0` removes it.

## Sources

- R. Shen, A. B. Olshen and M. Ladanyi, Bioinformatics 25 (2009), §§2.3–2.4, equations (9)–(11), <https://doi.org/10.1093/bioinformatics/btp543>.
