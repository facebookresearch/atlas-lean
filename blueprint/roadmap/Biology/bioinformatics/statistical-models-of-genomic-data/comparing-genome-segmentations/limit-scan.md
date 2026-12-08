# Limiting scan functional

For a set function `G` and `t`, with `G₁ = G Ã₁`,
`G₁R = G (Ã₁ ∪ R̃)` and `G_B = G B`,
`limitScan G t = (G₁ - t/(2-t) G₁R)² / (2t²(1-t)/(2-t)) + (G₁R - t(2-t) G_B)² / (t(1-t)²(2-t))`,
with division by `0` read as `0`.

## Sources

- H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods, "Generalized likelihood-ratio test for change-points", Theorem 2, display of `g_t`.
