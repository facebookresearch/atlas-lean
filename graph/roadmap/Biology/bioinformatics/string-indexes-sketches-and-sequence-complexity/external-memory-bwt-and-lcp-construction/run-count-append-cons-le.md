# Inserting a letter adds at most two runs

For words `l₁`, `l₂` and a letter `a`,
`runCount (l₁ ++ a :: l₂) ≤ runCount (l₁ ++ l₂) + 2`.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 3, proof of Theorem 2 (a symbol in the middle of a run of a different symbol creates two additional runs).
