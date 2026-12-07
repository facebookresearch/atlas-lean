# The ILP objective is linear in the inferred genotypes

If every inferred genotype
`F(c, m)` is nonnegative (hence in `{0, 1}`), the log-likelihood equals
`∑_((c, m) ∈ K) (a(c, m) + b(c, m) F(c, m))` with `a = log β`, `b = log (1 - α) - log β` where
`I c m = 1` and `a = log (1 - β)`, `b = log α - log (1 - β)` where `I c m = 0`.

## Sources

- S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The ILP formulation”, Eqs. (3)–(6), https://doi.org/10.1186/s12859-020-03736-7.
