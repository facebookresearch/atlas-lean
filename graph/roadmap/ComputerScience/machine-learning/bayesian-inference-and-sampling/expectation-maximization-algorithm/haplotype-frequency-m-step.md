# The EM update for haplotype frequencies

For $n\ge 1$ independent unrelated diploid individuals at $L\ge 1$
biallelic loci, let $g_i\in\{0,1,2\}^L$ be their unphased genotypes.
Suppose the two haplotypes of each individual are independent draws
from the same probability vector $h$ on $H=\{0,1\}^L$, and each
observed genotype has $P_h(g_i)>0$. Let $r_a$ be the posterior expected
number of copies of $a\in H$ computed at $h$.

An M-step is given by the probability vector

$$
h'_a=\frac{r_a}{2n}\qquad(a\in H).
$$

That is, $h'$ maximizes the part of the expected complete-data
log-likelihood that depends on the candidate frequencies $u$,

$$
F(u\mid h)=\sum_{a\in H:\,r_a>0} r_a\log u_a,
$$

over probability vectors $u$ on $H$ with $u_a>0$ whenever $r_a>0$.
A zero count contributes no term, even if the corresponding frequency
is zero.

## Depends on

- [Haplotype](../../../../Biology/population-genetics/selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/selection-recombination-equation/haplotype.md)
- [Probability distributions on a finite set](../../../../Probability/not-yet-classified/is-dist.md)
- [Iid Genotype](../../../../Biology/population-genetics/hardy-weinberg-law/iid-genotype.md)
- [Compatible haplotype pairs for an unphased genotype](compatible-haplotype-pairs.md)
- [Probability of an unphased genotype under random mating](unphased-genotype-probability.md)
- [Posterior haplotype counts from unphased genotypes](posterior-haplotype-counts.md)
- [The EM objective](em-q.md)

## Proof depends on

- [Nonnegativity of responsibilities](../../../../Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/responsibility-nonneg.md)
- [Responsibilities sum to one](../../../../Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/sum-responsibility.md)
- [Normalized weights form a probability vector](../../../../Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/is-dist-normalize-weights-or-zero.md)
- [Gibbs' inequality, logarithmic form](../../../../Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/sum-mul-log-le-sum-mul-log-normalize-wei.md)

## Sources

- Y. Yang et al., [*Efficiency of single-nucleotide polymorphism haplotype estimation from pooled DNA*](https://pmc.ncbi.nlm.nih.gov/articles/PMC165857/), PNAS 100 (2003), 7225–7230, Methods, EM Algorithm, complete-data likelihood and E-step and M-step displays for $K=1$.
- For the maximization with possible zero counts: `ProbabilityTheory.FiniteMixtureEM.sum_mul_log_le_sum_mul_log_normalizeWeightsOrZero` in `library/MathlibExt/Probability/Statistics/FiniteMixtureEM.lean` (the logarithmic Gibbs inequality).
