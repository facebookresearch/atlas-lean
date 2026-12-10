# Repeat Rate

For a text `s` of length `n` and `0 < k ≤ n`, return `some` of the fraction of its
`n - k + 1` valid starts whose length-`k` word occurs at least twice. Count every matching start,
including the first and overlaps. Return `none` when `k = 0` or `k > n`.

## Sources

- V. Phan, S. Gao, Q. Tran and N. S. Vo, BMC Bioinformatics 16 (Suppl 17), S3 (2015), Methods, definition of Rₖ. https://doi.org/10.1186/1471-2105-16-S17-S3
