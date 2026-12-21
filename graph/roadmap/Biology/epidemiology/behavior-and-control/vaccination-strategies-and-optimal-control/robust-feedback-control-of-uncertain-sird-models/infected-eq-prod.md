# Product formula for the infected count

For rate sequences `δ v d`, a gain `K`,
initial counts `S₀`, `I₀` and every day `k`, the infected count of `trajectory δ v d K S₀ I₀` is
`I(k) = I₀ * ∏ j ∈ range k, multiplier (δ j) (v j) (d j) K`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), proof of Lemma 4.1. https://doi.org/10.48550/arXiv.2011.00790
