# Poisson negative log-likelihood of interval multiplicities

Objective Eq. (2) at the
interval multiplicities `x j` (`μ_j = μ(e_I(j))` for integer multiplicities):
`∑_j (ρ_j x_j - r_j log(ρ_j x_j))`. Where every interval with reads has `ρ_j x_j > 0`, it is the
negative Poisson log-likelihood with the constant `∑_j log r_j!` removed
(`neg_log_prod_poissonProbMeasure`, `IntervalAdjacencyGraph.neg_log_likelihood`).

## Sources

- L. Oesper, A. Ritz, S. J. Aerni, R. Drebin, B. J. Raphael, Reconstructing cancer genomes from paired-end sequencing data, BMC Bioinformatics 13 (Suppl 6), S10 (2012), Eq. (2); <https://doi.org/10.1186/1471-2105-13-S6-S10>.
