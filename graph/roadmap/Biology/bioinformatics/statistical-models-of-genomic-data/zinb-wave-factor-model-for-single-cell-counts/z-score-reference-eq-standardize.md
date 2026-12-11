# Z Score reference eq standardize

For a retained gene in a finite panel, using its own reference observations as queries gives
`standardize (ref g)`: at `i` the value is `(ref g i − μ) / √v`, where `μ` and `v > 0` are
the reference mean and population variance, both with divisor `card ι`.
