# Burger-Lande stochastic house-of-cards variance

Under stabilizing selection, mutation and drift, the equilibrium genetic variance interpolates between the house-of-cards value $4n\mu V_s$ and the neutral value $2N_eV_m$.

Let an additive trait be controlled by $n$ diploid loci with mutation rate $\mu$ per locus and mutational effect variance $\alpha^2$, so $V_m=2n\mu\alpha^2$, let selection be Gaussian with strength $V_s>0$ (including environmental variance), and let the population have effective size $N_e$; assume rare-allele (house-of-cards) conditions $\mu\ll\alpha^2/V_s$.

**Theorem (Bürger and Lande, 1994).** Under the hypotheses above the expected equilibrium genetic variance is approximately

$$
\mathbb{E}V_G\approx\frac{4n\mu V_s}{1+V_s/(N_e\alpha^2)}.
$$

For $N_e\alpha^2\gg V_s$ this is the house-of-cards value $4n\mu V_s$, and for $N_e\alpha^2\ll V_s$ it is the neutral value $2N_eV_m$.

## Depends on

None.

## Proof depends on

- [House-of-cards approximation for polygenic mutation–selection balance](../../continuum-of-alleles-model-of-mutation-and-stabi/house-of-cards-approximation-to-mutation-selection-balance.md)
- [Lande's equilibrium genetic variance under mutation and stabilizing selection with linked loci](../../continuum-of-alleles-model-of-mutation-and-stabi/lande-equilibrium-variance-with-linked-loci.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Mutation-selection-drift model for a polygenic trait.
2. Diffusion/moment approximations of the equilibrium variance.
3. Limits recovering house-of-cards and neutral results.

## Sources

- [R. Burger and R. Lande, *On the distribution of the mean and variance of a quantitative trait under mutation-selection-drift balance*, Genetics 138 (1994), 901-912](https://doi.org/10.1093/genetics/138.3.901)
