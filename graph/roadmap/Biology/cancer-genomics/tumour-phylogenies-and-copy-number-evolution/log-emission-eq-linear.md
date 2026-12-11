# The log-likelihood of a binary genotype is linear in it

For all real `α, β` and
`f ∈ {0, 1}`,
`log w(1, f) = log β + (log (1 - α) - log β) f` and
`log w(0, f) = log (1 - β) + (log α - log (1 - β)) f`, where `w` is `emission α β` and
`log` is Lean's total logarithm.

## Sources

- S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The ILP formulation”: since `F(c, m)` is binary, `log w(c, m)` is replaced by a linear function of `F(c, m)`, https://doi.org/10.1186/s12859-020-03736-7.
