# Deleting letters removes at most two runs per letter

If `l₀` is a sublist of `l`, then
`runCount l ≤ runCount l₀ + 2 * (l.length - l₀.length)`.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 3, proof of Theorem 2 (each extra symbol creates at most two additional runs).
