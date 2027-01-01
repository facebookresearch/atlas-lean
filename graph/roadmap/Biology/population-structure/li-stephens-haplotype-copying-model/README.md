# Li–Stephens haplotype copying model

- [Site observation in the Li–Stephens model](obs.md)
- [Observation sequence of a reference panel and target haplotype](obs-2.md)
- [Li–Stephens copying transition probability](trans.md)
- [Li–Stephens emission probability](emit.md)
- [The Li–Stephens copying model](hmm.md)
- [Li–Stephens transition rows sum to one](trans-row-sum.md)
- [Uniform initial law over haplotypes sums to one](init-sum.md)
- [Biallelic emission probabilities sum to one](emit-sum-bool.md)
- [One step of the collapsed forward recursion](fast-step.md)
- [Forward variables of the collapsed recursion](fast-forward.md)
- [Collapse of the sum over predecessor haplotypes](sum-mul-trans.md)
- [The collapsed forward recursion computes the forward variables](fast-forward-eq-forward.md)
- [The likelihood of the target haplotype](likelihood-eq-sum-fast-forward.md)
- [Tabulated O(K) forward step](fast-step-tab.md)
- [Tabulated O(K) forward variables](fast-forward-tab.md)
- [Tabulated recursion computes the Li–Stephens forward variables](fast-forward-tab-get.md)
- [The tabulated Li–Stephens likelihood](likelihood-tab.md)
- [Tabulated recursion computes the haplotype likelihood](likelihood-tab-eq.md)

- [Diploid Li–Stephens copying prior](diploid-copying-prior.md)
- [Tabulated prediction for a symmetric diploid copying table](diploid-tabulated-prediction.md)
- [Imputed dosage from diploid genotype probabilities](imputed-diploid-dosage.md)
- [Diploid Li–Stephens model: collapsed forward step and imputed dosage as a posterior mean](diploid-li-stephens-phasing-and-genotype-imputat.md)
- [FLARE hidden Markov model for local ancestry](flare-local-ancestry-hmm.md)
- [MaCH mosaic model: per-marker crossover and error parameters, genotype emissions and read-count likelihood](mach-genotype-error-emission-and-read-count-likelihood.md)
- [MaCH imputed dosage and the estimated imputation $r^2$](mach-imputed-dosage-and-estimated-imputation-r2.md)
- [HAPMIX local-ancestry hidden Markov model](hapmix-local-ancestry-hidden-markov-model.md)
- [Archaic introgression detection](archaic-introgression-detection/README.md)

## Products of approximate conditionals

- [Ordered haplotype likelihood from approximate conditionals](ordered-pac-likelihood.md)
- [The copying conditionals for PAC-A](pac-a-copying-law.md)
- [PAC-A can depend on the order of haplotypes](pac-a-order-dependence.md)
- [Averaging the PAC likelihood over all orders removes order dependence](full-order-average.md)
- [Expected PAC likelihood over sampled orders](sampled-order-average.md)

For a fixed sample size $n$, the ordered likelihood is the [joint mass of the first $n$ draws](../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/joint-eq-prod.md). It is nonnegative and [sums to one over ordered samples](../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/sum-joint.md), including the empty sample. Only the [conditionals before that size](../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/joint-congr.md) matter. This normalization makes no assertion about the accuracy of the coalescent approximation.

For a nonempty panel the copying weights use [uniform initial probabilities](init-sum.md), [normalized transition rows](trans-row-sum.md) and [emissions normalized over the target allele](emit-sum-bool.md). There is no uniform reference index for an empty panel. The [constant-switch construction](hmm.md) takes a single switch probability, whereas Appendix A of [Li and Stephens, pp. 2231–2232, (A1)–(A6)](https://stephenslab.uchicago.edu/assets/papers/Li2003.pdf) allows a different recombination distance in each gap.

The averages use likelihoods, not log likelihoods. A fixed list of orders gives a mixture of reordered laws with equal weights, using the same list for every sample. The [full average](full-order-average.md) gives exact symmetry. The [sampled average](sampled-order-average.md) targets that value in expectation.
