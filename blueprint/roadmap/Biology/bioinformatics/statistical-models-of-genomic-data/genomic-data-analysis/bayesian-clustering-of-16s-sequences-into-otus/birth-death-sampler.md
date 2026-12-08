# CROP distance-based Gaussian mixture with sequence centers and birth–death sampling

For nonempty observations and a nonnegative dissimilarity in percent supplied by banded
pairwise alignment, use `joint`, `kernel`, `likelihood`, `labelProb` and `condLikelihood` of
`Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture`. The weights have its
symmetric Dirichlet prior, the variances its independent restricted inverse-gamma priors,
and centers its uniform prior without replacement on observation indices. The positive
component count has Poisson weights at `n + 1`; zero and counts exceeding the sample size
have zero posterior mass. Positive hyperparameters and `0 < L < U` ensure normalization.

The requested data are a birth/death proposal `Q`, its accepted transition `B`, a fixed-count
update kernel `G`, and the complete iteration `K = G ∘ₖ B`, satisfying `IsSampler`. The
sampler records the current labels and targets `augmentedPosterior`, whose conditional label
law uses the existing responsibilities; its parameter marginal is `jointPosterior`. Birth
mass is nonincreasing in the density at each sequence's assigned center with its assigned
cluster's variance, rather than ordered by raw distance across different clusters. The
birth/death stage preserves existing centers when adding a proposed center, while the
subsequent fixed-count stage may update all centers, weights, variances and labels.

The complete chain is stationary for the augmented posterior and converges to it in total
variation from every valid labeled start. This is an interface specification of the page's
ergodic birth–death MCMC procedure: no particular proposal formula, continuous-time clock,
convergence rate or global maximizer is asserted. The density identity fixes the
parameter-marginal `posteriorScore`. A finite trajectory of `K`, started at a valid state, is
summarized by `otuState`, which drops the burn-in prefix and selects the greatest parameter
posterior density among retained iterations, marginalizing labels for scoring. The selected
state's component count, centers and parameters define the OTUs.

The settings `[1, 9/4]` and `[9/4, 25/4]` give standard deviation intervals `[1, 3/2]` and
`[3/2, 5/2]` by `sqrt_mem_Icc_one_iff` and `sqrt_mem_Icc_nine_quarters_iff`. The reported
resolutions are about 3% and 5%, respectively, rather than exact dissimilarity cutoffs.
Repeated sequence values remain allowed: without replacement refers to observation indices.

## Sources

- X. Hao, R. Jiang and T. Chen, *Bioinformatics* 27 (2011), 611–618, Methods, "Gaussian mixture model", "The birth–death process" and "Prior setting", <https://doi.org/10.1093/bioinformatics/btq725>, PMCID PMC3042185; M. Stephens, *Annals of Statistics* 28 (2000), 40–74, <https://doi.org/10.1214/aos/1016120364>.
