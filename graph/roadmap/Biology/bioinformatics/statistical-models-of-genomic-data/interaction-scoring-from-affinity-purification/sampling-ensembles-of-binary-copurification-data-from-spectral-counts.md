# Sampling ensembles of binary co-purification data from spectral counts

Tucker, Loh and Berger's sampling framework converts each spectral count to a retention
probability, samples the cells and trials independently, and averages a binary interaction score
across trials. The definitions and guarantees are stated on the pages below.

## Count-derived retention probability

- [The count-one retention probability](observation-prob-one.md)
- [The probability that any spectrum is genuine](prob-any-genuine.md)
- [Strict monotonicity in the spectral count](observation-prob-strict-mono.md)
- [Convergence of the retention probability to one](tendsto-observation-prob.md)

## Binary matrices and trials

- [The probability of a specified binary matrix](matrix-law-singleton.md)
- [The Bernoulli law of one cell](cell-has-law.md)
- [Independence of cells](cells-independent.md)
- [The law of one trial](trial-has-law.md)
- [Independence of trials](trials-independent.md)

## Ensemble scores

- [The expected ensemble score](integral-ensemble-score.md)
- [Almost-sure convergence of ensemble scores](ae-tendsto-ensemble-score.md)

## Hart's Poisson approximation

- [The strict upper-tail interpretation of the score](exp-neg-poisson-score.md)

## Remarks

The source's claims beyond the results above. The probability $q_{ij}$ is the chance that at least
one of $n_{ij}$ independent spectra, each genuine with probability $p$, is genuine, so low-count
observations (counts of $1$ or $2$ make up nearly half of the positive entries in a large Drosophila
data set) are often dropped in a realization while high-count observations are almost always kept.
Because each realization has the same format as the binary input of an existing method, the method
is used without modification, and the ensemble mean averages over the uncertainty of low-count
observations; scores with unbounded negative values are truncated at $0$ before averaging. The null
intensity $\lambda_{AB} = N_A N_B / N$ is a rank-one matrix, so the Hart score, and related scores
such as HGSCore and SAINT, can be read as decomposing observations into a rank-one background plus
sparse true interactions. In benchmarks, about $120$ realizations sufficed for stable rankings.
(Tucker–Loh–Berger 2013, section "Sampling framework" and Discussion.)

## Sources

- G. Tucker, P.-R. Loh and B. Berger, "A sampling framework for incorporating quantitative mass spectrometry data in protein interaction analysis", *BMC Bioinformatics* 14 (2013), 299, section "Sampling framework" and Discussion, <https://doi.org/10.1186/1471-2105-14-299> (PMC3851523).
