# Likelihood ascent and phase ambiguity in haplotype EM

Consider the haplotype-frequency update $h'_a=r_a/(2n)$ for $n\ge 1$
independent unrelated diploid individuals at $L\ge 1$ biallelic loci.
Each individual's two haplotypes are independent draws from the same
probability vector $h$ on $\{0,1\}^L$. Their sum gives the unphased
genotype $g_i$, and $r_a$ is the expected sample count of haplotype $a$
given the genotypes at $h$. Assume $P_h(g_i)>0$ for each $i$, allowing
zero haplotype frequencies. Write $\ell(u)=\sum_i\log P_u(g_i)$ when
all the observed genotypes have positive probability under $u$.

For the two-locus case, write $A,B$ for allele $1$ at the respective
loci and $a,b$ for allele $0$. Consider this sample of $52$ individuals:

$$
\begin{array}{c|rrrrr}
g &(0,0)&(0,2)&(2,0)&(2,1)&(1,1)\\
\text{count}&3&1&5&3&40
\end{array}
$$

## Depends on

- [Haplotype](../../../../Biology/population-genetics/selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/selection-recombination-equation/haplotype.md)
- [Probability distributions on a finite set](../../../../Probability/not-yet-classified/is-dist.md)
- [Iid Genotype](../../../../Biology/population-genetics/hardy-weinberg-law/iid-genotype.md)
- [Compatible haplotype pairs for an unphased genotype](compatible-haplotype-pairs.md)
- [Probability of an unphased genotype under random mating](unphased-genotype-probability.md)
- [Posterior haplotype counts from unphased genotypes](posterior-haplotype-counts.md)
- [The EM update for haplotype frequencies](haplotype-frequency-m-step.md)
- [Log-likelihood of a latent-variable model](log-lik.md)
- [Strict local maximum](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-strict-local-max.md)
- [Observation](../../../../Biology/population-genetics/conservation-genetics/estimating-squared-linkage-disequilibrium/observation.md)
- [Genotype Prob](../../../../Biology/population-genetics/conservation-genetics/estimating-squared-linkage-disequilibrium/genotype-prob.md)

## Proof depends on

- [EM ascent for nonnegative finite mixtures](../../../../Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/prod-sum-mul-le-of-surrogate-le.md)
- [Responsibility of a single contributing component](../../../../Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/responsibility-eq-one.md)

## Expansion

- Show that every observed genotype retains positive probability under $h'$.
- Establish $\ell(h')\ge\ell(h)$ without assuming that every phase has positive weight.
- When each $g_i$ has at most one entry equal to $1$, show that one step returns the actual chromosome counts divided by $2n$.
- For the displayed sample, verify a strict local maximum of $\ell$ on the frequency simplex that is not global.
- Determine the attracting fixed points for the starts $(0.01,0.5,0.2,0.29)$ and $(0.45,0.1,0.05,0.4)$ in haplotype order $AB,Ab,aB,ab$.

## Background

The full positivity hypotheses of the following general bounds need not hold for incompatible pairs or absent haplotypes.

- [The evidence lower bound](elbo-le-log-lik.md)
- [The EM theorem](log-lik-le-of-em-q-le.md)
- [EM iterates have monotone likelihood](log-lik-iterate-monotone.md)

For the distinction between the sample likelihood and identification from population probabilities:

- [Two-locus haplotype frequencies are identified by genotype frequencies](../../../../Biology/population-genetics/linkage-disequilibrium-and-haldane-s-map-functio/two-locus-haplotype-frequencies-are-identified-b.md)

## Sources

- Y. Yang et al., [*Efficiency of single-nucleotide polymorphism haplotype estimation from pooled DNA*](https://pmc.ncbi.nlm.nih.gov/articles/PMC165857/), PNAS 100 (2003), 7225–7230, Methods, EM Algorithm, for the update only ($K=1$).
- Original reference for haplotype estimation: L. Excoffier and M. Slatkin, [*Maximum-likelihood estimation of molecular haplotype frequencies in a diploid population*](https://doi.org/10.1093/oxfordjournals.molbev.a040269), Molecular Biology and Evolution 12 (1995), 921–927 (not read; unverified).
- The two-locus sample is a separate example, not attributed to either paper.
