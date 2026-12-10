# Poisson likelihood of interval multiplicities

The likelihood `∏_j P(r_j | ρ_j μ_j)` of
the read counts `r` under the multiplicity `μ`, the read count of interval `j` being Poisson with
mean `ρ_j μ_j` (`μ_j = μ(e_I(j))`), independently over intervals: the factor of interval `j` is the
probability that the Poisson law `poissonProbMeasure (ρ_j μ_j)` on `ℝ` gives the point `r_j`.

## Sources

- L. Oesper, A. Ritz, S. J. Aerni, R. Drebin, B. J. Raphael, Reconstructing cancer genomes from paired-end sequencing data, BMC Bioinformatics 13 (Suppl 6), S10 (2012), Methods, Eq. (2); <https://doi.org/10.1186/1471-2105-13-S6-S10>.
