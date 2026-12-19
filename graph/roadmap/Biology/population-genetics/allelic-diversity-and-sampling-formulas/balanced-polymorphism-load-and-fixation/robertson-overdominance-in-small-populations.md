# Robertson's theorem on overdominance in small populations

Heterozygote advantage does not always preserve variation in a finite population: Robertson showed that overdominance delays the loss of variation relative to neutral drift only if the deterministic equilibrium frequency is roughly between $0.2$ and $0.8$, and hastens it otherwise.

Let a diploid population of effective size $N$ carry two alleles with genotype fitnesses $1 - s_1$, $1$, $1 - s_2$ for $AA$, $Aa$, $aa$, with $s_1, s_2 > 0$, deterministic equilibrium $\hat p = s_2/(s_1 + s_2)$, and let the allele frequency follow the Wright–Fisher diffusion with this selection, started at $\hat p$. Let $\bar t(\hat p)$ be the mean time until one allele is lost and $\bar t_0(\hat p)$ its neutral value.

**Theorem (Robertson, 1962).** Under the hypotheses above, for fixed $\hat p$ and $N(s_1 + s_2) = S$ held fixed, the sign of $\bar t(\hat p) - \bar t_0(\hat p)$ depends only on $(\hat p, S)$; Robertson's diffusion calculations show that for the values of $S$ he studied (of order $1$ to $10$) there is a threshold $p_*(S)$, close to $0.2$, with

$$
\bar t(\hat p) > \bar t_0(\hat p) \iff p_*(S) < \hat p < 1 - p_*(S),
$$

so overdominance with an extreme equilibrium frequency hastens fixation; the thresholds are obtained numerically from the diffusion mean absorption time and depend mildly on $S$.

## Depends on

- [Kimura–Ohta mean absorption time of a neutral allele](../../diffusion-theory/wright-fisher-diffusion/mean-absorption-time.md)
- [Directional selection, overdominance and underdominance at one locus](../../selection-migration-and-transmission/one-locus-selection-dynamics/one-locus-viability-selection-regimes.md)

## Proof depends on

- [Kimura–Ohta mean absorption time of a neutral allele](../../diffusion-theory/wright-fisher-diffusion/mean-absorption-time.md)
- [Directional selection, overdominance and underdominance at one locus](../../selection-migration-and-transmission/one-locus-selection-dynamics/one-locus-viability-selection-regimes.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Diffusion with overdominant selection and its mean absorption time.
2. Reduction of the comparison to the parameters $\hat p$ and $S = N(s_1 + s_2)$.
3. Numerical threshold $p_*(S)$ and the two regimes.

## Sources

- [A. Robertson, *Selection for heterozygotes in small populations*, Genetics 47 (1962), 1291–1300](https://doi.org/10.1093/genetics/47.9.1291)
