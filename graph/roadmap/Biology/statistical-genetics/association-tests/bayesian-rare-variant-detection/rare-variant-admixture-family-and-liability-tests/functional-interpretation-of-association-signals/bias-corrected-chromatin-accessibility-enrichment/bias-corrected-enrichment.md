# Bias Corrected Enrichment

The bias-corrected enrichment `z_{jk} = (y_{jk} - mean_b y^{(b)}_{jk}) / sd_b y^{(b)}_{jk}`,
with the expected counts `E` passed explicitly (instantiated as `expectedCounts X`) and the
background standard deviation `sd_b` Bessel-corrected (`backgroundSD`). Meaningful when the
background standard deviation is positive (required by `gchromVAR` as `hsd`); a zero divisor
gives `0` by Lean's convention `x / 0 = 0`.
