# Presence/absence matrix of gene families

For genes of a finite type `Gene`, gene `g`
belonging to the family `fam g` and lying in the genome `genome g`, entry `(i, j)` is `true` if
some gene of family `i` lies in genome `j` and `false` otherwise: `x_ij = 1` if and only if family
`i` has at least one member in genome `j`. Row `i` is the pattern `X_i = (x_ij)_j` of family `i`.

## Sources

- G. Gautreau, A. Bazin, M. Gachet, et al., "PPanGGOLiN: depicting microbial diversity via a partitioned pangenome graph", PLoS Comput. Biol. 16(3) (2020), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model".
