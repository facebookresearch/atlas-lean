# Sved–Reed–Bodmer theorem on truncation selection and the number of balanced polymorphisms

With independent multiplicative heterozygote advantage the segregational load grows exponentially in the number of loci; Sved, Reed and Bodmer showed that under truncation selection on heterozygosity the surviving fraction stays bounded away from zero while each locus remains marginally overdominant.

Let $n$ unlinked diallelic loci in an infinite randomly mating population be at allele frequency $1/2$ and linkage equilibrium, so the number $H$ of homozygous loci is $\mathrm{Bin}(n, 1/2)$. Compare multiplicative fitness $(1-s)^H$, $0 < s < 1$, with truncation selection keeping exactly the individuals with $H \le T_n = n/2 + c\sqrt n$ for a fixed real $c$.

**Theorem (Sved, Reed and Bodmer, 1967).** Under the hypotheses above, the multiplicative model has mean fitness relative to the all-heterozygous genotype $(1 - s/2)^n \to 0$, whereas under truncation

$$
\lim_{n \to \infty}\mathbb{P}\big(H \le n/2 + c\sqrt n\big) = \Phi(2c) \in (0,1),
$$

and, for all sufficiently large $n$ (so that $\lfloor T_n \rfloor$ lies in $\{1, \dots, n-1\}$), at each locus the heterozygote survives with probability $\mathbb{P}(H' \le T_n)$ strictly exceeding the homozygote's $\mathbb{P}(H' \le T_n - 1)$, where $H' \sim \mathrm{Bin}(n-1, 1/2)$. This marginal overdominance at frequency $1/2$ is a one-locus statement; it does not by itself establish stability of the full multilocus equilibrium.

## Depends on

- [Segregational load at an overdominant equilibrium](../../selection-migration-and-transmission/one-locus-selection-dynamics/segregational-load.md)

## Proof depends on

- [Segregational load at an overdominant equilibrium](../../selection-migration-and-transmission/one-locus-selection-dynamics/segregational-load.md)
- [Directional selection, overdominance and underdominance at one locus](../../selection-migration-and-transmission/one-locus-selection-dynamics/one-locus-viability-selection-regimes.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multiplicative overdominant model and its exponentially decaying mean fitness.
2. Normal approximation for the surviving fraction under truncation.
3. Marginal overdominance at each locus for large $n$, and its limits.

## Sources

- [J. A. Sved, T. E. Reed and W. F. Bodmer, *The number of balanced polymorphisms that can be maintained in a natural population*, Genetics 55 (1967), 469–481](https://doi.org/10.1093/genetics/55.3.469)
