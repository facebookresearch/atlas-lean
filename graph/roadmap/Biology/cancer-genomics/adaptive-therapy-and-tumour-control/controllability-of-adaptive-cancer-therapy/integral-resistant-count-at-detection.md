# Resistant mean at detection: bound and first-order limit

Let `0 ≤ d < b`, `1 < M`,
`T = (ln M) / (b - d)`, and let `m` be any mean of the Poisson coordinate of the cell noise.
Then:

* the expected number of cells alive at time `T` is `M`;
* for `0 ≤ u ≤ 1`, `E[R(T)] ≤ u M ln M / (1 - d / b)`;
* `E[R(T)] / (u M ln M / (1 - d / b))` tends to `1` as `u` decreases to `0`.

## Sources

- L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540, <https://doi.org/10.1038/nature11219> (PMC3436069), main text (branching-process model of pre-existing KRAS mutations) and Supplementary Appendix §§1.1, 2 and 4; Y. Iwasa, M. A. Nowak, F. Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566, <https://doi.org/10.1534/genetics.105.049791>, abstract (mean number of resistant cells at detection size `M`).
