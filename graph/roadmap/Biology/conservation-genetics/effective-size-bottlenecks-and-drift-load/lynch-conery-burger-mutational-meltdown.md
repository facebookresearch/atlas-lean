# Lynch-Conery-Burger mutational meltdown theory for small populations

Fixation of deleterious mutations lowers fitness and population size, which raises the fixation rate; with empirical mutation parameters this mutational meltdown makes populations with effective sizes below about $100$ vulnerable within roughly $100$ generations.

Consider a population with carrying capacity $K$, in which each individual produces $R$ offspring before density regulation and deleterious mutations arise at rate $U$ per genome per generation with selection coefficients drawn from a distribution $\phi$, acting multiplicatively. In a generation where the census size is $N$ and the effective size $N_e$, a new mutation with effect $s$ fixes with Kimura's probability $u_{N,N_e}(s) = (e^{2N_es/N} - 1)/(e^{4N_es} - 1)$.

**Theorem (Lynch, Conery and Bürger, 1995).** The expected number of deleterious fixations per generation is

$$
2NU\int u_{N,N_e}(s)\,\phi(ds),
$$

and each fixation multiplies mean fitness by $1 - s$; once the mean number of surviving offspring falls below replacement, $N$ and $N_e$ decline, which increases $u_{N,N_e}$ and accelerates fixation, a positive feedback to extinction. The quantitative conclusions are regime-conditional simulation findings of the source, not theorems: with empirical estimates of the rate and effects of spontaneous deleterious mutations, populations with effective sizes below about $100$ (census sizes below about $1000$) are highly vulnerable to extinction by mutational meltdown on time scales of about $100$ generations, and doubling the mutation rate reduces population longevity by about one half.

## Depends on

- [Neutral fixation probability equals the initial frequency](../../population-genetics/diffusion-theory/wright-fisher-diffusion/kimura-fixation-neutral.md)
- [Inbreeding, variance and eigenvalue effective population sizes](../../population-genetics/effective-population-size/effective-population-size-definitions.md)

## Proof depends on

- [Closed form of Kimura's fixation probability for nonzero σ](../../population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/kimura-fixation-eq-of-ne-zero.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The individual-based model with carrying capacity, fecundity and multiplicative deleterious mutations, asexual and sexual.
2. Fixation probabilities of new deleterious mutations from Kimura's diffusion formula and the resulting fixation flux, including mutations inherited by founders.
3. The feedback between fitness decline and population size, and simulations of extinction times for empirical mutation parameters.

## Sources

- [Lynch, Conery and Bürger, *Mutation Accumulation and the Extinction of Small Populations*, The American Naturalist (1995)](https://doi.org/10.1086/285812)
