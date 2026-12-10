# Marginal Likelihood regularization closure

Marginalizing exactly-one signaling-gene attachments in a nested effects model gives
the product of row-wise mixtures of independent knockdown densities. Knockdown `k` affects
an E-gene attached to `j` precisely when `j` is reflexively reachable from `k`. The alternative
is a mixture of the uniform null and `Beta(1, β k)`; all expressions are density evaluations,
not probabilities of singleton observations. The local effect/null likelihood ratio exceeds
one exactly when the alternative density does.

Independent Laplace priors on raw binary edges give the stated log posterior wherever the
likelihood is positive, with a graph-independent normalizing constant. The regularization
parameter is nonnegative. The source's choice of this parameter by minimizing AIC is
methodological context; no AIC-fitting or selection assumptions are imposed here.

Attachment priors depending only on positive-length transitive closure give equal likelihood
for equal closures and allow a likelihood maximum among closed representatives. Uniform
attachments are an instance. The analogous posterior restriction holds when the graph prior is
closure-invariant as well. In the chain counterexample, a graph-dependent attachment prior gives
different likelihoods within one closure class, and for `lam > 2 * log r` the Laplace edge prior
centred on the chain makes the chain, which is not transitively closed, a maximum a posteriori
network.

The observation domain includes both endpoints of `[0,1]`. Mathlib's Beta density uses zero
at those endpoints, a valid density representative. Positivity is therefore required only
for the real-log identity, rather than silently assuming it at every admissible observation.

## Sources

- H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka, T. Beißbarth, "Large scale statistical inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386, sections "Generalized Inference Framework" and "Regularization", https://doi.org/10.1186/1471-2105-8-386.
