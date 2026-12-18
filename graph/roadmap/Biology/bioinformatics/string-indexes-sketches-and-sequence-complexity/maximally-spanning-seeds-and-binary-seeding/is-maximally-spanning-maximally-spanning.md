# Corollary 1: the procedure is maximally spanning

For every query `Q`, reference `R` and
position `i`, the output `S = maximallySpanning Q R i` is maximally spanning for `i`: every element
of `S` covers `i`, and no seed of `Q` and `R` covering `i` starts before `S.begin` or ends after
`S.end`.

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", Corollary 1 and its proof. https://doi.org/10.1038/s41467-019-09977-2
