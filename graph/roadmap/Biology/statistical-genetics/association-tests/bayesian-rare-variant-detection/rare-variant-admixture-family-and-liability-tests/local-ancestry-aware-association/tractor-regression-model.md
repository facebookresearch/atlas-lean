# Tractor Regression Model

The Tractor regression model of phased data at a biallelic SNP, with linear predictor `η = X β`
for the Tractor design `X` and a coefficient vector `β` over all its columns. For a binary phenotype
the success probability of individual `i` is `σ(η i)`, so its log odds equal `η i`, and the outcomes
are conditionally independent Bernoulli observations given the design. For a continuous phenotype
the conditional mean is `η i` and the fit minimizes `∑ i, (y i - η i) ^ 2`. The likelihood-ratio
statistic is twice the supremum over all coefficients of the Bernoulli log likelihood minus its
supremum over the null coefficients, which set every allele-count coefficient to zero; the test
removes `extra + 2` parameters. Each ancestry dosage is at most `2`, each ancestry's allele count is
at most its dosage, and the allele counts sum to the genotype count. Atkinson et al. (2021) state
the two-way model, whose association test compares "the full model with a model fit without the risk
allele", the "(two-degrees-of-freedom) model".
