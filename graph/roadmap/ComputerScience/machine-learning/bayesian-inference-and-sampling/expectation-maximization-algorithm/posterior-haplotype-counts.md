# Posterior haplotype counts from unphased genotypes

Let $g_1,\ldots,g_n$ be the unphased genotypes of $n\ge 1$ independent
unrelated diploid individuals at $L\ge 1$ biallelic loci. Each has two
independent haplotypes of common law $h$ on $H=\{0,1\}^L$. Assume
$P_h(g_i)>0$ for every observation, where $P_h$ is the genotype law.

Let $\mathcal C(g_i)$ list each compatible pair once. For
$J=(b,c)\in\mathcal C(g_i)$ define its posterior weight $q_i(J)$ and,
for $a\in H$, the expected sample count $r_a$ by

$$
q_i(J)=\frac{w_J h_b h_c}{P_h(g_i)},\qquad
r_a=\sum_{i=1}^n\sum_{J\in\mathcal C(g_i)} q_i(J)m_J(a).
$$

Here $w_J$ counts the orders of $J$ and $m_J(a)$ counts the copies of
$a$ in it. An incompatible pair has posterior weight zero.

## Depends on

- [Haplotype](../../../../Biology/population-genetics/selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/selection-recombination-equation/haplotype.md)
- [Compatible haplotype pairs for an unphased genotype](compatible-haplotype-pairs.md)
- [Probability distributions on a finite set](../../../../Probability/not-yet-classified/is-dist.md)
- [Iid Genotype](../../../../Biology/population-genetics/hardy-weinberg-law/iid-genotype.md)
- [Probability of an unphased genotype under random mating](unphased-genotype-probability.md)
- [Posterior of a latent-variable model](posterior.md)
- [Responsibilities of a nonnegative finite mixture](../../../../Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/responsibility.md)
- [Expectation under a finite weight](../../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation.md)

## Proof depends on

None.

## Sources

- Y. Yang et al., [*Efficiency of single-nucleotide polymorphism haplotype estimation from pooled DNA*](https://pmc.ncbi.nlm.nih.gov/articles/PMC165857/), PNAS 100 (2003), 7225–7230, Methods, EM Algorithm, observed-data likelihood, E-step probabilities and numerator of the M-step update for $K=1$.
