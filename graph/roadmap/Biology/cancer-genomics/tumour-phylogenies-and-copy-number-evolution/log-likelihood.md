# Log-likelihood objective of the ILP

For noise rates `α, β`, an incomplete observed
matrix `I` and a complete extended matrix `E`,
`∑_((c, m) ∈ K) log w(c, m)`, where `K` is the set of known entries of `I` and
`w(c, m) = emission α β (I c m) (F(c, m))` with `F` the inferred genotype; unknown entries
contribute nothing.

## Sources

- S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, Eqs. (1)–(2) (“the values of the unknown entries of the input matrix do not factor into the objective function”) and “The ILP formulation”, Eqs. (3)–(6), https://doi.org/10.1186/s12859-020-03736-7.
