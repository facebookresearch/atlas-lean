# Potential overlaps found by Algorithm 1

The strings that the first phase of the FSG
algorithm (Algorithm 1) processes in `m` iterations, starting from the letters `c` of the alphabet
`Γ` with `suff(c) > 0` and `substr(c) > suff(c)`, and extending each processed string `β` to `cβ`
when `suff(cβ) > 0` and `substr(cβ) > suff(cβ)`. Each processed string costs one step of
`2 |Γ| + 1` queries: `pref(β)` and, for each letter `c`, `suff(cβ)` and `substr(cβ)`.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3, Algorithm 1.
