# Closed walk in the complete de Bruijn graph

A closed walk of length `m` is a sequence
`c : ℕ → Fin k → Fin σ` of words with `0 < m`, an arc (`DeBruijnAdj`) from `c j` to `c (j + 1)` for
every `j`, and `c (j + m) = c j` for every `j`; its nodes are `c 0, …, c (m - 1)`.

## Sources

- D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023), 1154–1161, Methods, Minimum decycling sets.
