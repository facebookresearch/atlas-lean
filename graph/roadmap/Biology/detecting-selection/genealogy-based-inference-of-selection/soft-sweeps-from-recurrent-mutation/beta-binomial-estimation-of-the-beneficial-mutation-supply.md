# Beta-binomial estimation of the beneficial mutation supply from soft sweeps

The likelihood below is exact for the stated sampling model. Its use for soft sweeps in a finite population relies on the source’s approximation for the allele frequency; the likelihood identity does not prove that approximation.

**Theorem.** Let $\theta > 0$, and let a finite set of populations $i$ (possibly empty) have sample sizes $n_i$ and allele-$1$ counts $k_i$, both nonnegative integers. Suppose that, independently across populations, the frequency $X_i$ of allele $1$ in population $i$ has the law $\mathrm{Beta}(\theta/2, \theta/2)$ and, given $X_i$, the number of copies of allele $1$ among the $n_i$ sampled beneficial sequences has the law $\mathrm{Binomial}(n_i, X_i)$ (the [law of the allele-$1$ count](../allele-count-law.md)). Then the probability of the observed counts $(k_i)$ is the [likelihood](../supply-likelihood.md)

$$L(\theta) = \prod_i \binom{n_i}{k_i} \frac{(\theta/2)^{(k_i)}\,(\theta/2)^{(n_i - k_i)}}{\theta^{(n_i)}},$$

a product of beta-binomial masses. Here $x^{(j)} = x(x+1)\cdots(x+j-1)$ is the rising factorial with $x^{(0)}=1$, the product over no populations is $1$, and $n_i-k_i$ is natural subtraction (truncated at $0$). If $k_i>n_i$, the binomial coefficient and the whole factor are $0$. The same conventions apply in the beta-function formula. In beta-function form, this is the source's Equation (1), [$L(\theta) = \prod_i \binom{n_i}{k_i} B(k_i + \theta/2,\, n_i - k_i + \theta/2)/B(\theta/2, \theta/2)$](../supply-likelihood-eq-beta.md), with $B$ the beta function.

## Related topics

- [Single-origin probability as a product](../num-alleles-prob-one-eq-prod.md): for $\theta > 0$ and $n \ge 1$, the Ewens probability that all $n$ sampled beneficial sequences descend from a single mutational origin (a hard sweep in the sample) is $\prod_{i=1}^{n-1} i/(i + \theta)$, which is also [$\Gamma(n)\,\Gamma(1 + \theta)/\Gamma(n + \theta)$](../num-alleles-prob-one-eq-gamma.md).
- [Maximum-likelihood estimate of $\theta$](../is-supply-mle.md): a $\hat\theta > 0$ with $L(\theta) \le L(\hat\theta)$ for every $\theta > 0$. The [estimated supply](../supply-estimate.md) is $\hat\theta/2$ and the [estimated effective size](../effective-size-estimate.md) is $\hat N_e = \hat\theta/(2\mu)$, which, for $\mu \ne 0$, [equals $N$ exactly when $\hat\theta = 2N\mu$](../effective-size-estimate-eq-iff.md).
- [Without a two-allele sample there is no maximum-likelihood estimate](../not-is-supply-mle-of-monomorphic.md): if every sample carries a single allele and some sample has at least two sequences, no $\hat\theta$ maximizes $L$.
- [Two alleles prove a soft sweep](../two-le-num-origins-of-allele-ne.md): if each origin carries a fixed allele and two sampled sequences carry different alleles, the sample has at least two mutational origins. In a sample of size at least two, [one allele is compatible with one origin and with two](../exists-num-origins-eq-one-and-two.md).

## Sources

- P. S. Pennings, S. Kryazhimskiy and J. Wakeley, "Loss and recovery of genetic diversity in adapting populations of HIV", *PLoS Genetics* 10 (2014), e1004000, Equation (1) and Methods section "Estimating the supply rate of resistance mutations", <https://doi.org/10.1371/journal.pgen.1004000> (PMC3900388).
- P. S. Pennings and J. Hermisson, "Soft sweeps II: molecular population genetics of adaptation from recurrent mutation or migration", *Molecular Biology and Evolution* 23 (2006), 1076–1084, <https://doi.org/10.1093/molbev/msj117>: the strong-selection Ewens approximation for the number of origins in a sample, cited by the source (its reference 4) for the beta law and the number of origins.
