# PAINTOR annotation-informed fine-mapping across independent loci

The binary annotation
prior is logistic and factors independently across SNPs; the conditional Z-score law is
`N(Sigma (effects ∘ C), Sigma)`. The capped locus sums, their product likelihood, normalized
configuration posteriors, and SNP inclusion posteriors are defined above. For every coefficient
vector γ and locus j: the inclusion prior equals 1 / (1 + exp (-(γ none + ∑ k, γ (some k) * (if
a j i k then 1 else 0)))) and the prior masses of all binary configurations sum to 1; the
likelihood and each locus evidence are positive, the configuration posteriors sum to 1 over the
capped configurations, and each inclusion posterior lies in [0, 1]. The EM objective is concave
in the new annotation coefficients with the old posterior weights fixed. An exact M-step
maximizes this objective; maximum-likelihood fits and annotation-deletion fits are represented
by `MaximumLikelihoodFit`, `EMStep`, and `WithoutAnnotationFit`. For a maximum-likelihood fit
γfull and a fit γnull without annotation k (the remaining coefficients refitted), annotationLRT
is nonnegative and equals 2 log (likelihood γfull / likelihood γnull).

The density formulation assumes positive-semidefinite LD matrices with unit diagonal and a
continuous, strictly positive Gaussian density `f`; this specifies the nonsingular observation
model and ensures positive evidence. Likelihoods and all posterior/EM sums use the same fixed
causal-count cap. The independent product prior is not renormalized over that cap: the locus
sums are the truncated marginal likelihood used in the finite configuration approximation.
Finite attained fits are hypotheses of the likelihood-ratio clause, not existence claims.

## Sources

- G. Kichaev et al., "Integrating functional data to prioritize causal variants in statistical fine-mapping studies", PLoS Genetics 10 (2014), e1004722, https://doi.org/10.1371/journal.pgen.1004722, Methods, "PAINTOR probabilistic model" (Equations 1–5), "Model fitting", and "Measuring enrichment significance". Kichaev et al. sum over all causal indicator vectors and "restrict the total number of potential causal variants at each locus to three or less in practice" (Methods, PAINTOR probabilistic model). The source does not prove the normalisation, positivity and range clauses or the nonnegativity of the likelihood-ratio statistic.
