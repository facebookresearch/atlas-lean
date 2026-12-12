# Balding and Nichols's Dirichlet coancestry model and conditional match probabilities

If subpopulation allele frequencies are Dirichlet around population frequencies with coancestry $\theta$, the chance that the next allele is of type $i$, after $n_i$ of $n$ were, is $(n_i\theta + (1-\theta)p_i)/(1+(n-1)\theta)$.

Let $\theta \in (0,1)$ and let population allele frequencies $p_1,\dots,p_k$ be positive with $\sum_i p_i = 1$. Assume the subpopulation frequency vector is Dirichlet with parameters $p_i(1-\theta)/\theta$, and that alleles are sampled independently from the subpopulation frequencies.

**Theorem (Balding and Nichols, 1995).** Given that $n_i$ of $n$ previously sampled alleles are of type $i$, the next sampled allele is of type $i$ with probability

$$
P(\text{type } i \mid n_i, n) = \frac{n_i\theta + (1-\theta)p_i}{1 + (n-1)\theta}.
$$

Consequently, given that a suspect has genotype $AA$, the probability that another individual from the same subpopulation also has genotype $AA$ is $\frac{(2\theta + (1-\theta)p_A)(3\theta + (1-\theta)p_A)}{(1+\theta)(1+2\theta)}$, and for a heterozygote $AB$ it is $\frac{2(\theta + (1-\theta)p_A)(\theta + (1-\theta)p_B)}{(1+\theta)(1+2\theta)}$. The homozygote match probability exceeds the product-rule value $p_A^2$ whenever $\theta \gt 0$ and $0 \lt p_A \lt 1$, because its numerator factors exceed $p_A(1+\theta)$ and $p_A(1+2\theta)$; the heterozygote match probability can lie on either side of $2p_Ap_B$, for example it equals $3/8 \lt 1/2$ when only $A$ and $B$ occur, $p_A = p_B = 1/2$ and $\theta = 1/2$.

## Depends on

- [Dirichlet distribution](../../../../Probability/distributions/continuous/dirichlet-distribution/dirichlet-law/dirichlet-measure.md)
- [Fixation index of equally weighted subpopulations](../../wright-s-f-statistics/fst.md)

## Proof depends on

- [Posterior predictive of the Dirichlet–multinomial model](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/posterior-predictive-dirichlet-measure.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Dirichlet model for subpopulation frequencies with mean $p$ and coancestry $\theta$.
2. Pólya-urn predictive formula obtained from Dirichlet-multinomial conjugacy.
3. Sequential computation of homozygote and heterozygote match probabilities and comparison with the product rule.

## Sources

- [Balding and Nichols, *A method for quantifying differentiation between populations at multi-allelic loci and its implications for investigating identity and paternity*, Genetica (1995)](https://doi.org/10.1007/BF01441146)
