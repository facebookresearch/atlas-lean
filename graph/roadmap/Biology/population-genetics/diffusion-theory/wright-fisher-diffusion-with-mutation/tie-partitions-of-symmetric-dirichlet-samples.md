# Tie partitions of samples from symmetric Dirichlet frequencies

Let $K\ge 2$ and $n\ge 1$ be integers and let $\alpha>0$. Draw the allele
frequencies $(X_1,\ldots,X_K)$ from the symmetric Dirichlet distribution
with parameter $\alpha/K$ per allele. Conditional on these frequencies,
draw $n$ genes independently, each with probability $X_i$ of carrying
allele $i$. Let $\Pi$ partition the sample positions by equality of their
alleles.

For every set partition $\pi$ of $\{1,\ldots,n\}$ with at most $K$ blocks,
the unconditional probability satisfies

$$\Pr(\Pi=\pi)=P_K(\pi),$$

where $P_K$ is the [finite-mixture partition formula](../../../../Probability/bayesian-statistics/infinite-mixture-models/finite-partition-prob.md)
with total concentration $\alpha$. The event specifies the blocks but not
which allele labels them.

## Depends on

- [Dirichlet distribution](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/dirichlet-distribution/dirichlet-law/dirichlet-measure.md)
- [The multinomial sampling model](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/categorical-seq-kernel.md)
- [Tie partition of a sequence of draws](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/tie-partition.md)
- [Closed-form partition probability of a finite symmetric Dirichlet mixture](../../../../Probability/bayesian-statistics/infinite-mixture-models/finite-partition-prob.md)

## Proof depends on

- [Concentration of the Dirichlet law on the open simplex](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/dirichlet-distribution/dirichlet-law/ae-dirichlet-measure.md)
- [The sequence likelihood depends only on the label counts](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/seq-likelihood-eq-prod-pow.md)
- [The marginal likelihood is a Dirichlet integral](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/dirichlet-distribution/lintegral-prod-pow-dirichlet-measure.md)
- [Rising-factorial form of the marginal likelihood](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/dirichlet-distribution/dirichlet-marginal-eq-prod-asc-pochhamme.md)
- [Measurability of the tie partition event](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/measurable-set-tie-partition-eq.md)
- [Characterization of the tie partition](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/tie-partition-eq-iff.md)
- [Falling factorial count for embeddings](../../../../Combinatorics/elementary-enumeration/counting-injections-between-finite-types/falling-factorial-count-for-embeddings.md)

## Sources

- Thomas L. Griffiths and Zoubin Ghahramani, *The Indian buffet process: an introduction and review*, J. Mach. Learn. Res. 12 (2011), 1185–1224, Section 2.2, Equations 3–4.
