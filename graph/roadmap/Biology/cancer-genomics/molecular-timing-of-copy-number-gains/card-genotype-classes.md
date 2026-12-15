# Number of genotype classes of an allelic copy-number state

Let `g` be an admissible
minor copy number at total copy number `h`, that is, `g ≤ h` and `g ≤ h - g`. Then the set
`{0, g, h - g, h}` of genotype classes of the state `(g, h)` has `1` element if `h = 0`
(homozygous deletion), `2` if `h ≥ 1` and `g = 0` (loss of heterozygosity), `3` if `g ≥ 1`
and `g = h - g`, that is, `h = 2 * g` and `g ≥ 1` (balanced state), and `4` otherwise,
when `1 ≤ g < h - g`.

## Sources

- C. D. Greenman et al., Biostatistics 11 (2010) 164–175, Section 3 and Table 1, https://doi.org/10.1093/biostatistics/kxp045.
