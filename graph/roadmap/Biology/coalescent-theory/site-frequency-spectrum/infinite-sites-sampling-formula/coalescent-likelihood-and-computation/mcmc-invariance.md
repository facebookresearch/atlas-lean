# Metropolis–Hastings samplers over genealogies

Kuhner, Yamato and Felsenstein use a Markov chain to sample genealogies of nonrecombining sequences from a single randomly mating population of constant size. They fix a sampling value $\Theta_0$ of $\Theta = 4N_e\mu$, where $N_e$ is the effective population size and $\mu$ the neutral mutation rate per site per generation. Their [target density](fixed-parameter-genealogy-posterior.md) weights the coalescent prior by the probability of the observed sequences on each tree.

A step selects a node at random and uses the [local rearrangement and acceptance rule](genealogy-neighbourhood-step.md). The property to establish is invariance of the target under the full step, including node selection. The same run supplies genealogies for [evaluating a likelihood curve](genealogy-reweighting.md) at other parameter values.

## Depends on

- [The Kingman genealogy prior in mutations per site](mutation-scaled-genealogy-prior.md)
- [Posterior density of a genealogy at a fixed population parameter](fixed-parameter-genealogy-posterior.md)
- [Local Metropolis step for a fixed genealogy neighbourhood](genealogy-neighbourhood-step.md)
- [Reweighting genealogies from one chain for a likelihood curve](genealogy-reweighting.md)
- [The genealogy-integrated likelihood and its kernels](coalescent-likelihood-kernel.md)
- [The site likelihood by pruning](../../../../phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/likelihood-eq-sum-prune.md)

## Proof depends on

- [Posterior measure of a potential](../../../../../Probability/bayesian-statistics/bayesian-inverse-problems/posterior.md)
- [Metropolis–Hastings kernel for a prior-reversible proposal](../../../../../Probability/bayesian-statistics/function-space-mcmc/mh-kernel.md)
- [Metropolis–Hastings with a prior-reversible proposal is reversible for the posterior](../../../../../Probability/bayesian-statistics/function-space-mcmc/is-reversible-mh-kernel.md)
- [The posterior is invariant for Metropolis–Hastings with a prior-reversible proposal](../../../../../Probability/bayesian-statistics/function-space-mcmc/invariant-mh-kernel.md)

## Expansion

1. Specify the full proposal kernel, including the law for choosing the target node, the boundaries of the erased region and the case where the target's parent is the root. Give the forward and reverse proposal densities on the redrawn coordinates, with their normalizing factors.
2. Establish prior reversibility of this proposal. Check the hypotheses of the linked kernel results, including the representation of the sequence likelihood by a measurable potential. Account for zero likelihoods. Give the Hastings ratio and establish detailed balance and invariance for the resulting genealogy chain. Treat convergence and mixing separately.
3. Give the normalization and conditions for interpreting the reweighting statistic as an estimate of a relative likelihood.
4. Treat a state that includes mutation parameters as well as topology and coalescence times separately: specify its reference measure, posterior, [peeling likelihood](../../../../phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/likelihood-eq-sum-prune.md) and proposal for those parameters.

## Background

- [Detailed balance for Metropolis–Hastings](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/mh-detailed-balance.md) for probability mass functions.

## Sources

- M. K. Kuhner, J. Yamato and J. Felsenstein, *Estimating effective population size and mutation rate from sequence data using Metropolis–Hastings sampling*, Genetics 140 (1995), 1421–1430, published abstract. <https://doi.org/10.1093/genetics/140.4.1421>
- M. K. Kuhner, J. Yamato and J. Felsenstein, *Applications of Metropolis-Hastings genealogy sampling*, IMA Volumes in Mathematics and its Applications 87 (1997), 183–192, [authors' manuscript](https://felsenst.github.io/papers/ima/ima.tex), Introduction (lines 78–91, 122–127) and Methods (lines 140–156, 168–228).
- J. Felsenstein, M. K. Kuhner, J. Yamato and P. Beerli, *Likelihoods on coalescents: a Monte Carlo sampling approach to inferring parameters from population samples of molecular data*, IMS Lecture Notes–Monograph Series 33 (1999), 163–185, [authors' manuscript](https://felsenst.github.io/papers/ims/ims.tex), §3 (lines 299–303), §4 (lines 334–384) and §5 (lines 394–410).
- S. Tavaré, Ancestral inference in population genetics, in *Lectures on Probability Theory and Statistics*, Lecture Notes in Math. 1837, Springer, 2004, 1–188, Sections 9.4–9.5, Algorithm 9.1, equation (9.5.2) and Fig. 9.1 (not read; unverified).
