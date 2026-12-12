# Whittemore-Halpern nonparametric linkage scoring

The S_all allele-sharing score for affected pedigree members has null mean and variance computable from uniform inheritance vectors, and the standardized NPL statistic summed over pedigrees is asymptotically normal.

Let a pedigree have affected members $a_1,\dots,a_r$ and inheritance vector $v$ uniformly distributed over $\{0,1\}^{2m}$ under no linkage ($m$ non-founders), let $h$ range over collections choosing one allele from each affected person, and let $b_j(h)$ count how many times founder allele $j$ appears in $h$.

**Theorem (Whittemore and Halpern, 1994).** Under the hypotheses above the score

$$
S_{\mathrm{all}}(v)=2^{-r}\sum_{h}\prod_{j}b_j(h)!
$$

has null mean $\mu$ and variance $\sigma^2$ computed by averaging over $v$; pedigrees with $\sigma_k=0$ (for example one affected member, where $S_{\mathrm{all}}\equiv1$) are excluded. For independent pedigrees of bounded size with weights $\gamma_k>0$ and $\max_k\gamma_k/(\sum_k\gamma_k^2\sigma_k^2)^{1/2}\to0$, the statistic $Z=\sum_k\gamma_k(S_k-\mu_k)/(\sum_k\gamma_k^2\sigma_k^2)^{1/2}$ is asymptotically $N(0,1)$ under no linkage by the Lindeberg–Feller theorem.

## Depends on

None.

## Proof depends on

- [The Lander–Green forward recursion](../../family-based-and-pedigree-methods/lander-green-multipoint-pedigree-likelihood/likelihood-eq-forward.md)
- [Lindeberg–Feller central limit theorem](../../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Inheritance vectors and founder alleles.
2. The S_all allele-sharing score and its null moments.
3. Standardized NPL statistic and its limit.

## Sources

- [A. S. Whittemore and J. Halpern, *A class of tests for linkage using affected pedigree members*, Biometrics 50 (1994), 118-127](https://doi.org/10.2307/2533202)
