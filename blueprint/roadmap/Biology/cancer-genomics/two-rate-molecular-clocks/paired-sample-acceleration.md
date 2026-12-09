# Paired Sample Acceleration

The retrospective paired-sample estimate is `(relapseOnly / shared) * (diagnosis / elapsed)`,
where `elapsed` is time from diagnosis to relapse. It is `none` if the shared count is zero,
if `diagnosis ≤ 0`, or if `elapsed ≤ 0`.

## Sources

- M. Gerstung, C. Jolly, I. Leshchiner et al., *The evolutionary history of 2,658 cancers*, Nature 578 (2020), 122–128 (https://doi.org/10.1038/s41586-019-1907-7), Methods, “Real-time estimation of WGD and MRCA”: the estimate `a = n_R / n_D * t_D / t_R` from the counts shared by both samples and private to the relapse. The `none` cases are this definition's convention.
