# Dirichlet-marginal dependence ratio

For Dirichlet parameters `λ` (one column) and `λ'`
(a pair of columns) and two alignment columns `x y : Fin N → Option A`,
`R = P(D_ij) / (P(D_i) P(D_j))`, where `P(D_ij)` is the Dirichlet–multinomial marginal
likelihood of the gap-free pair counts with parameter `λ'` on every pair of residues, and
`P(D_i)`, `P(D_j)` are those of the residue counts of each column with parameter `λ` on every
residue.

## Sources

- L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633, <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model", equations (2), (3) and (4).
