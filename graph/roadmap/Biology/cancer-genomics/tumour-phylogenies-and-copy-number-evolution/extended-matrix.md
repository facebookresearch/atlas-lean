# Extended matrix of an incomplete binary matrix

Column `m` of `M` becomes the `k + 1`
columns `(m, none) = m⁺` and `(m, some l) = m⁻_(l+1)` for `l : Fin k`. Where `M[c, m] = 1`,
`M_e[c, m⁺] = 1` and `M_e[c, m⁻_(l+1)] = 0`; where `M[c, m]` is `0` or missing, all `k + 1`
entries are missing.

## Sources

- S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, Proposition 1, conditions (1)–(2), https://doi.org/10.1186/s12859-020-03736-7.
