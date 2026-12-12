# Least prefix MEC cost for a fixed grouping of the rows covering a site

For a site `i` and a
set `P` of rows, the least cost on the sites `j ≤ i` over all row groupings `g` and haplotypes `h₀,
h₁` such that the rows covering `i` with `g r = true` are exactly `P`; the cost counts the observed
entries that differ from the haplotype of their row's group (`h₁` for `g r = true`, `h₀` otherwise).
It is `0` when no grouping qualifies.
