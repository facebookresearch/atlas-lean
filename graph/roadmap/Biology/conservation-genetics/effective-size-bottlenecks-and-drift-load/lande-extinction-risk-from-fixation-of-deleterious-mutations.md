# Lande's extinction risk from the fixation of new mildly deleterious mutations

Fixation of mildly deleterious mutations limits population persistence: with a common selection coefficient the approximate mean extinction time grows like $e^{4N_es}/N_e$, but with gamma-distributed effects only polynomially in $N_e$.

Consider a randomly mating population of constant census size $N$ and effective size $N_e$ without environmental or demographic stochasticity. New mutations arise at rate $U$ per genome per generation, with selection coefficient $s$ against heterozygotes and $2s$ against homozygotes drawn from a distribution $\phi$; a new mutant fixes with probability $u(s) = (e^{2N_es/N} - 1)/(e^{4N_es} - 1)$, and each fixation reduces the intrinsic rate of increase, initially $r_0 \gt 0$, by $2s$.

**Theorem (Lande, 1994).** Replacing the random cumulative decline by its mean, the intrinsic rate of increase declines at rate $4NU\int s\,u(s)\,\phi(ds)$ per generation, giving the approximate mean time to extinction

$$
\bar t = \frac{r_0}{4NU\int s\,u(s)\,\phi(ds)}.
$$

This mean-decline approximation is accurate when extinction requires many fixations, that is, when $r_0$ is large compared with the decrements $2s$; for a fixed effect with $r_0 \lt 2s$ the first fixation already causes extinction and the expected time is the whole waiting time to it. In the regime $N_es/N \ll 1$, where $u(s) \approx (2N_es/N)/(e^{4N_es} - 1)$, a common coefficient $s$ gives $\bar t$ asymptotically proportional to $e^{4N_es}/N_e$ for $4N_es \gt 1$, and for fixed $N_e$ it is minimised near $\hat s = 0.4/N_e$, so nearly neutral mutations are the most dangerous. If $s$ is gamma distributed with coefficient of variation $c$, then $\bar t$ is asymptotically proportional to $N_e^{1+1/c^2}$ for $4N_e\bar s \gt 1$, in particular to $N_e^2$ for exponentially distributed effects: effect laws with substantial mass near $0$ give polynomial rather than exponential growth. With mutation data from Drosophila, effective sizes of order $10^3$ may still carry a substantial risk.

## Depends on

- [Neutral fixation probability equals the initial frequency](../../population-genetics/diffusion-theory/wright-fisher-diffusion/kimura-fixation-neutral.md)
- [Inbreeding, variance and eigenvalue effective population sizes](../../population-genetics/effective-population-size/effective-population-size-definitions.md)

## Proof depends on

- [Closed form of Kimura's fixation probability for nonzero σ](../../population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/kimura-fixation-eq-of-ne-zero.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Kimura's fixation probability of a new semidominant deleterious mutation with census and effective sizes distinguished.
2. The rate of decline of the intrinsic growth rate as a mutation flux weighted by fixation probability and homozygous effect, and the resulting mean extinction time.
3. Asymptotics for a common selection coefficient, the minimising coefficient $0.4/N_e$, and the gamma family of effect distributions.

## Sources

- [Lande, *Risk of population extinction from fixation of new deleterious mutations*, Evolution (1994)](https://doi.org/10.1111/j.1558-5646.1994.tb02188.x)
