# Genealogies of soft sweeps

In a soft sweep, several copies of the beneficial allele with independent origins contribute to its fixation.

For adaptation from recurrent mutation, Pennings and Hermisson (2006, Soft sweeps III, Model and Analytical Derivations) describe a sample taken directly after fixation by a structured coalescent in the growing beneficial and shrinking ancestral parts of the population: lineages at the selected site coalesce or escape the beneficial part by a back-in-time mutation, and at a linked neutral locus also by recombination. The Ewens law of the partition of a sample of size $n$ into ancestral haplotypes, one per independent origin (their Soft sweeps II), is stated in [beta-binomial estimation of the beneficial mutation supply from soft sweeps](../../genealogy-based-inference-of-selection/soft-sweeps-from-recurrent-mutation/beta-binomial-estimation-of-the-beneficial-mutation-supply.md) and is not restated here; in Pennings and Hermisson's notation its parameter is $\Theta_b = 2N_e u_b$, where $u_b$ is the mutation rate to the beneficial allele. Combining the haplotype partition with a neutral coalescent for the ancestral haplotypes before the selective phase gives the spectrum of ancestral polymorphisms; conditionally on $k$ haplotypes, singletons and $(n - 1)$-tons occur in the ratio $(k - 1) : 1$, so the spectrum is symmetric for $k = 2$.

For adaptation from standing variation, Hermisson and Pennings (2005) approximate the number of independent copies present at the environmental change that go on to fix by a Poisson law with mean $\lambda = \Theta_u\log(1 + R_\alpha)$, obtained by equating $1 - e^{-\lambda}$ with their fixation probability from the standing variation, where $\Theta_u = 4N_e u$ and $R_\alpha = 2hs_b/(2h's_d + 1/(2N_e))$ is the relative selective advantage. The probability that more than one independent copy fixes, given fixation, is then $1 - \lambda e^{-\lambda}/(1 - e^{-\lambda})$ (their Equation 20, derived here from the Poisson law), which vanishes as $\Theta_u \to 0$.

## Depends on


- [Ewens sampling formula](../../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/ewens-prob.md)
- [Law of the number of alleles](../../ewens-watterson-test/num-alleles-prob-eq.md)
- [Beta-binomial estimation of the beneficial mutation supply from soft sweeps](../../genealogy-based-inference-of-selection/soft-sweeps-from-recurrent-mutation/beta-binomial-estimation-of-the-beneficial-mutation-supply.md)
- [Selective-phase lineage events in a recurrent-mutation sweep](recurrent-mutation-sweep-coalescent.md)

## Expansion

1. Specify the quantitative forward haploid recurrent-mutation model and give the one-generation coalescence, mutation-escape, and recombination-escape approximations conditional on the beneficial-allele frequency path (Equations (3)–(5)). The selective phase and elementary lineage transitions are defined separately.
2. Justify the neutral-equilibrium carrier law in Equation (12) and state the ancestral polymorphism spectrum averaged over the number of origins, conditioning on more than one origin as in Equations (11) and (15). The spectrum at fixed $k$ and its singleton-to-$(n-1)$-ton ratio are separate results.
3. Set out the standing-variation model at the environmental change. Obtain the Poisson mean $\Theta_u\log(1+R_\alpha)$ by matching the fixation probability in Equation (8), and give the conditional probability of fixation from more than one independent copy (Equation (20)), including the reported validity regime $\alpha_d\ge 10$ and the limit as $\Theta_u\to 0$.

## Proof depends on

- [Ancestral frequency spectrum conditional on the number of origins](conditional-ancestral-sweep-spectrum.md)
- [Singleton-to-highest-frequency ratio in the ancestral spectrum](soft-sweep-singleton-ratio.md)

## Sources

- P. S. Pennings and J. Hermisson, Soft sweeps III: the signature of positive selection from recurrent mutation, PLoS Genet. 2 (2006), e186, Model and Analytical Derivations. <https://doi.org/10.1371/journal.pgen.0020186>
- J. Hermisson and P. S. Pennings, Soft sweeps: molecular population genetics of adaptation from standing genetic variation, Genetics 169 (2005), 2335–2352, Equations 8 and 20 and the surrounding text. <https://doi.org/10.1534/genetics.104.036947>
