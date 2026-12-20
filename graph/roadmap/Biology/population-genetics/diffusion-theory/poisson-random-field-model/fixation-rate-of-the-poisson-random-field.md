# Fixation rate of the Poisson random field

Let $\theta \ge 0$ and $\sigma$ be real. In the Poisson random field model, new mutations arise at distinct sites at expected rate $\theta/2$ per generation in a population of $2N$ gene copies, each as a single copy, so at frequency $1/(2N)$; the frequency of each new mutant then follows, independently of the other sites and with no further mutation at its site, the [Wright–Fisher diffusion](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with genic selection $\sigma = 2Ns$, with time in units of $2N$ generations. Each new mutation is eventually fixed with probability $u_\sigma(1/(2N))$ ([Kimura's fixation probability, process form](../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-fixation.md)), so the expected number of new mutations arising in one unit of time that are eventually fixed is

$$R_N = 2N \cdot \frac{\theta}{2} \cdot u_\sigma\Bigl(\frac{1}{2N}\Bigr),$$

where $u_\sigma$ is [Kimura's fixation probability](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md). As $N \to \infty$,

$$R_N \to \frac{\theta}{2} K_\sigma = \frac{\theta \sigma}{1 - e^{-2\sigma}} \quad (\sigma \ne 0), \qquad R_N = \frac{\theta}{2} \text{ for every } N \quad (\sigma = 0),$$

where $K_\sigma$ is the [slope constant](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-slope.md). By the [probability current of the Poisson random field density](current-prf-density.md), the limiting rate $\theta K_\sigma/2$ is the current $\sigma F(x) - \frac{1}{2} F'(x)$ of the [Poisson random field density](prf-density.md) $\varphi_{\theta,\sigma}$ at every $x \in (0, 1)$, where $F(y) = y(1 - y)\, \varphi_{\theta,\sigma}(y)$.

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Kimura's fixation probability, process form](../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-fixation.md)
- [Kimura's fixation probability](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md)
- [Slope constant of Kimura's fixation probability](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-slope.md)
- [Sawyer–Hartl Poisson random field density](prf-density.md)
- [Probability current of the Poisson random field density](current-prf-density.md)

## Proof depends on

- [Scaled new-mutant limit at fixed α, closed-form version](../fixation-and-absorption-in-the-wright-fisher-dif/tendsto-nat-cast-mul-one-div-of-kimura-f.md)
- [Neutral fixation probability equals the initial frequency](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-neutral.md)

## Remarks

Per generation the flux is $R_N/(2N) = \mu \cdot 2N\,u_\sigma(1/(2N))$, with $\theta = 4N\mu$: the [selected origination flux](../../../molecular-evolution/selected-origination-flux/finite-size-correction.md) with $u = \mu$ and $S = 2\sigma$, whose neutral case is the [neutral origin flux](../../../molecular-evolution/neutral-substitution-expected-eventual-fixer-ori.md).

Sawyer and Hartl obtain the corresponding limit for independent discrete Wright–Fisher chains of a haploid population of $N$ genes started at $1/N$ (their Theorem 2, with their (7) for the chain's fixation probability, which replaces $u_\sigma(1/N)$); their mutation rate $\mu$ is $\theta/2$ here, their $\gamma$ is $\sigma$, and their unit of $N$ generations is the unit of $2N$ generations here. Durrett obtains the same rate, (7.63), by introducing mutations at a frequency $\delta$ and letting $\delta \to 0$. Sawyer and Hartl multiply the rate by $2t_{\mathrm{div}}$, under the assumptions stated before their (13), to approximate the expected number of fixed differences between two species that diverged $t_{\mathrm{div}}$ time units ago. That the number of sites fixed by a given time is asymptotically Poisson is stated in the Moran scaling on [Time-inhomogeneous Poisson random field with legacy polymorphisms](time-dependent-poisson-random-fields/time-inhomogeneous-poisson-random-field-with-legacy-polymorphisms.md) (its theorem on fixations). The reading of the current as mass carried through $(0, 1)$ to fixation is on [Probability current and boundary mass](../../../../Probability/stochastic-calculus/fokker-planck-equation/probability-current-and-boundary-mass.md).

## Sources

- S. A. Sawyer and D. L. Hartl, Population genetics of polymorphism and divergence, *Genetics* 132 (1992), 1161–1176, <https://doi.org/10.1093/genetics/132.4.1161>, p. 1165, (7), (10)–(12) and Table 1, and p. 1174, Theorem 2.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>, §7.4, Example 7.12 (the fixation probability from $1/(2N)$), and §7.11, "Fixation rate", (7.63), with the table of §7.11.1; Durrett's $\gamma$ is $\sigma$ here. Read in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>, whose chapter and page numbers match the published edition.
