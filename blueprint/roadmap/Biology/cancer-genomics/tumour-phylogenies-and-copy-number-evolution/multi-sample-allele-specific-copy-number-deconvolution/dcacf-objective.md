# Dcacf Objective

The D-CACF objective `D = ‖F^A - AU‖ + ‖F^B - BU‖` (`dcacfAlleleDeviation` on each allele)
of the copy-number mixture `X` against the observed allele-specific fractional copy-number
matrices `FA` and `FB`, for `m` segments of `ℓ s` genomic positions and `k` samples. The
predicted matrices are `X.fractionalCopyNumberA` and `X.fractionalCopyNumberB`, whose entries
are the `∑ i, a s i * u i p` and `∑ i, b s i * u i p` of the source.
