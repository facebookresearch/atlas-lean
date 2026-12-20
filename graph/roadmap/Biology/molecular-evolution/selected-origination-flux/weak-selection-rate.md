# Weak-selection substitution rate

Let $u\ge 0$ be the neutral rate per generation and $S\in\mathbb R$ the
scaled selection coefficient. In the diploid convention $S=4Ns$, $N>0$
is the effective population size and $s$ the fitness increment per copy
of the new allele under additive selection.

The **weak-selection rate model** assigns the rate

$$k(u,S)=uF(S),\qquad F(S)=K_{S/2}=\begin{cases}
1 & S=0,\\
S/(1-e^{-S}) & S\ne 0,
\end{cases}$$

where $K$ is the [slope constant of Kimura's fixation function](../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-slope.md).
The multiplier is defined even for $u=0$; it denotes the ratio $k(u,S)/u$
only for $u>0$.

## Depends on

- [Slope constant of Kimura's fixation function](../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-slope.md)

## Sources

- P. Tataru, M. Mollion, S. Glémin and T. Bataillon, *Inference of Distribution of Fitness Effects and Proportion of Adaptive Substitutions from Polymorphism Data*, Genetics 207 (2017), 1103–1119, [PMC5676230.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC5676230/), Method, paragraph before (1), text following (1) and equation (4). The convention here uses their fixation multiplier, with $N$ for $N_e$ and a neutral rate as baseline rather than a neutral divergence count.
- ATLAS, `Domains.Biology.PopulationGenetics.Diffusion.WrightFisher`, `kimuraSlope`, for the slope function including its value at zero. Here its argument is $\sigma=S/2$.
