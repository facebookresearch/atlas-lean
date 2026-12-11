# Model identities

Haplotype-dosage QTL regression and posterior IBD relationships for a connected diallel.
Finite inheritance-restricted multiset states have normalized inheritance-HMM posteriors.
A random homolog label is obtained by drawing a genotype and then a uniform homolog position;
a random diplotype label instead uses a uniform unordered pair of distinct positions.
Distinct positions retain their multiplicity even when their labels agree. Two clones' labels
are drawn independently, including when the clone indices coincide.
The Gaussian residual law, common nuisance prior, Gaussian GCA null, and chromosome-excluded
Gaussian polygenic law define both fits and their posterior DIC scores. BayesC marginals are
specified by a supplied joint prior with exact zero sums; independence of constrained effects
is not assumed. Positive variances, nontrivial inclusion probabilities, even ploidy at least two,
nonempty scan/averaging sets, a level strictly between 0 and 1, and, for every stratified
permutation, scanned locus and fit, a positive finite marginal likelihood and an integrable
posterior mean and deviance are explicit conditions. Measurements and their covariates use arbitrary
finite clone-specific counts. Stratified permutations shuffle genotype posteriors within populations
while fixing responses and the observation design, and recompute posterior-dependent polygenic
relationships for each fit. The epistasis dosage uses the displayed product of single-locus
posteriors. The wanted claims: (1) at each clone and locus the haplotype dosages sum to the ploidy
`φ` and the diplotype dosages to `φ choose 2`; (2) the random homolog label is haplotype `k` with
probability (dosage of `k`)`/φ`, and the random diplotype label is `kk'` with probability (dosage of
`kk'`)`/(φ choose 2)`; (3) the two-locus epistasis dosage is the product of the two single-locus
haplotype dosages; (4) for any additive effects, the expected additive value of a cross is `φ/2`
times the sum of the general combining abilities (mean haplotype effects) of its dam and sire; (5)
for every nonempty locus set `S`, the additive and dominance relationship matrices over `S` are
positive semidefinite and equal `φ`, respectively `φ choose 2`, times the mean over `S` of the
probability that independent homolog (respectively diplotype) labels of the two clones agree; (6) at
each scanned locus the polygenic covariance matrix is positive semidefinite and is the covariance of
the polygenic Gaussian law; (7) each fit's response law has the Gaussian likelihood as its density;
(8) the permutation distribution function of the scan maximum is at least `1 - level` at the
permutation threshold; (9) a locus is detected exactly when it is scanned and `DIC(null) - DIC(QTL)`
exceeds the threshold.

## Sources

- R. R. Amadeu, P. R. Muñoz, C. Zheng and J. B. Endelman, "QTL mapping in outbred tetraploid (and diploid) diallel populations", Genetics 219 (2021), iyab124, Equations 1–9 and "Model selection", https://doi.org/10.1093/genetics/iyab124. The source states the dosages, the model and the relationship matrices, with `A` and `D` read as `φ` and `φ choose 2` times IBD probabilities (Equations 2–9). The source does not prove claims (1), (4), (6), (7) or (8), or the positive semidefiniteness in (5). In the source the BayesC mixing probabilities and the variances carry priors, the genome scan's alternative is the additive model (Equation 1), polygenic relationships average the chromosomes that contain no QTL, and permutations shuffle phenotypes within each F1 population; here the hyperparameters are fixed, the QTL fit also has digenic dominance and a dominance polygenic effect, only the scanned locus's chromosome is left out, and genotype posteriors are shuffled.
