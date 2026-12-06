# Hierarchical Poisson model of location-specific contact counts

For a finite survey and a positive number of age groups, there is a fixed-parameter
probability law of conditionally independent Poisson counts. Its home, work, school and
other means are respectively `σ λH (ν + δH)`, `σ λW (w + δW)`, `σ λS (s + δS)` and
`σ λO`. Sociabilities and rates are positive, cohabitant counts are natural, attendance
is binary, and backgrounds are nonnegative. `Fin K` relabels ages `1, …, K`.

The log-rate prior averages hyperparameters over the cell and its available orthogonal
neighbors. The statement also records integrable counts with these expectations, the
affine home expectation for every cohabitant count, background work and school
expectations on a day without attendance, and cancellation of sociability in ratios.
Ratios use real totalized division, so the cancellation also holds at zero denominators.
Neighboring log-rates contain both cells' hyperparameters with positive averaging
coefficients, expressing coupling along both age axes. No distribution for the
hyperparameters or sociability is specified: the law is conditional on their fixed
values, and no marginal independence or quantitative smoothness bound is asserted.

## Sources

- K. Prem, A. R. Cook and M. Jit, "Projecting social contact matrices in 152 countries using contact surveys and demographic data", PLoS Computational Biology 13(9) (2017), e1005697, Materials and methods, "Hierarchical model of POLYMOD contact data", Eq. (1), and Results, "Contact patterns at home". https://doi.org/10.1371/journal.pcbi.1005697.
