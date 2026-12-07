# Flanking conditions at a side

The side `σ` of `v` meets one of the two conditions that each
prevent a unitig ending at `v` from being continued through `σ`: it has more than one incident edge,
counting `ε` edges; or it has exactly one, which joins it to a side with more than one incident
edge. A single `ε` edge joins `σ` to the side of the placeholder vertex that carries all of them,
two for each sequence of at least `k` letters, so it meets the second condition.

## Sources

- Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.2 (cases (i) and (ii) for a flanking vertex).
