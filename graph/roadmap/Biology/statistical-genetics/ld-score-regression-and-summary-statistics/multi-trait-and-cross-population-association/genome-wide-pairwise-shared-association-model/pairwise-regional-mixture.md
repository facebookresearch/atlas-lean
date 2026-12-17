# Likelihood, posterior and shared-fraction identities of the pairwise regional mixture

As defined by Pickrell et al. (2016), for a nonempty finite partition of the genome, `L i j` is the
marginal likelihood of the observed GWAS effect estimates and standard errors for two traits in
block `i`, under model `j`, including the correction for correlation caused by overlapping samples.
No independence of the two traits' statistics is assumed. The product model in
`genomeMixtureLikelihood` implements the source's approximation that genomic blocks are independent.

The five models reuse `ColocHypothesis`: `.h0` affects neither trait, `.h1` only trait 1,
`.h2` only trait 2, `.h4` has one shared causal variant, and `.h3` has two distinct causal
variants. Thus the source's model 3 is `.h4` here. The regional priors lie in `StdSimplex`;
they are probabilities of block models, rather than per-variant configuration weights.

On the support of the data, the regional density relative to the null is prior times Bayes
factor summed over the five models, the relative log-likelihood is the sum of its block
logarithms, and Bayes' normalization gives the displayed posterior model probabilities.
Nonnegative densities and positive null density are the likelihood/Bayes-factor domain;
positive mixture density is required only for the data whose log-likelihood and posterior
are evaluated. Alternative densities and individual prior probabilities may vanish.

`penalty` is the log hyperprior, up to an additive constant. A fitted prior maximizing the
hyperprior-weighted genome density also maximizes the penalized relative log-likelihood on
its support. Its `.h4` coordinate estimates the shared-block proportion: the expected
fraction of blocks assigned one shared causal variant under the fitted mixture is precisely
this coordinate. This is the mixture interpretation of detectable shared influences.

The source's displayed likelihood omits a data-dependent null factor; it is expressed here
as a relative likelihood. No particular overlap-correction or penalty formula is specified.

## Sources

- J. K. Pickrell et al., "Detection and interpretation of shared genetic influences on 42 human traits", Nature Genetics 48 (2016), 709–717, doi:10.1038/ng.3570, section "Identification of genetic variants that influence pairs of traits" and Figure 1.
