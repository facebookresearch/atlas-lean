# Logarithmic read length

`readLength L̄ n = ⌊L̄ * Real.log n⌋₊`, the read length
`L = L̄ ln (n)` rounded down to a natural number (`Real.log 0 = 0`, and `⌊r⌋₊ = 0` for
`r < 0`).

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Section 3, `L = L̄ ln (n)`, and footnote 3 on non-integer values that are meant to be integers.
