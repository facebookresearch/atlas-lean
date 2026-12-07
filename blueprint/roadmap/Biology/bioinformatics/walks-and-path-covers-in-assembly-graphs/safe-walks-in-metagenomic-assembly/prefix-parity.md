# Prefix parity

`prefixParity L 0 = false` and
`prefixParity L (k + 1) = prefixParity L k ⊕ L k` (with `L k = false` for `k ≥ n - 1`).

## Sources

- G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput mate-pair reads*, arXiv:1502.01975 (2015), Section II.
