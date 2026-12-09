# Maximal unitigs cover each reliable `k`-mer exactly once

Let `k ≥ 2` and `a ≥ 1`, and let
`U` satisfy the conditions of Definition 1 without reverse complements for the multiset `R`
(`IsMaximalUnitigSet k a R U`). Then every string `q` of length `k` with `a ≤ occ q R` occurs
exactly once in `U`: `occ q U.val = 1`.

## Sources

- A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods, Preliminaries (the maximal unitigs partition the `k`-mers of `R`).
