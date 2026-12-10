# Over a union of regions, the convolution of the regions' allocated counts

For finitely
many regions with independent rates `λ_r ~ rateLaw (μ r) (σsq r)`, `μ r, σsq r > 0`, each with a
probability distribution `p r` over its possible mutations, and a cohort factor `C > 0`: the mass
function `unionCountPMF` of the total count over the sets `I r` is the convolution of the laws of
the counts that the regions allocate to their sets by binomial thinning of their Poisson totals
(`integral_poissonBinomialSplit_eq_negBinomialPMF`), the law of the sum of these counts when they
are independent.
