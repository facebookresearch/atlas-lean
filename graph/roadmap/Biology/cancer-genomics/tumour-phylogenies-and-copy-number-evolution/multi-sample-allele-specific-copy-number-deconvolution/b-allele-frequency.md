# B-allele frequency of a copy-number mixture

The B-allele frequency of segment `s` in
sample `p` is `fractionalCopyNumberB s p / fractionalCopyNumber s p`, which is `0` when
`fractionalCopyNumber s p = 0`, as Lean's `x / 0 = 0`.

## Sources

- S. Zaccaria and B. J. Raphael (2020), Methods, section "Inference of allele-specific fractional copy numbers", and Supplementary Method 1, Supplementary Equation 13 (`β = f^B / f`); the value `0` where the fractional copy number is `0` follows Lean's convention `x / 0 = 0`.
