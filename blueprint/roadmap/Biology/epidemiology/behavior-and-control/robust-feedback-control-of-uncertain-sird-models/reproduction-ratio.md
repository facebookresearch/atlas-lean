# Reproduction ratio of the controlled model

For rates `δ v d`, a gain `K` and counts
`S`, `I`, `reproductionRatio δ v d K S I = δ * (S + I) / S / (v * K + d)`, with Lean's
convention that division by `0` gives `0`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Section 2.1, remark on the epidemiology model (the ratio `R_0(k)`). https://doi.org/10.48550/arXiv.2011.00790
