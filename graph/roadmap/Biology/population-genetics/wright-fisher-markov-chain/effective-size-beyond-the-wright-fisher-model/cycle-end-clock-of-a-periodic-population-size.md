# Cycle-end clock of a periodically varying population size

For a neutral Wright–Fisher population whose size is $\nu(t)$ times a reference size, with $\nu$ continuous and positive, the diffusion is the reference-size diffusion $Y$ run on the clock $A(t) = \int_0^t \nu(s)^{-1}\, ds$, $X_t = Y_{A(t)}$. If $\nu$ is periodic with period $T_0 > 0$, then $A(kT_0) = kT_0/\nu_H$ for every integer $k \ge 0$, where $\nu_H = T_0/\int_0^{T_0} \nu(s)^{-1}\, ds$ is the harmonic mean of $\nu$ over a period: at the ends of whole cycles the clock is that of a constant relative size $\nu_H$. This is the diffusion form of the harmonic-mean effective size of Wright (1938). For the sinusoidal size $1 + \varepsilon \sin(\omega t)$ with $0 \le \varepsilon < 1$, the long-run harmonic average of the size is $\sqrt{1 - \varepsilon^2}$, the [harmonic-mean effective size of a sinusoidally varying population](harmonic-mean-size-of-a-sinusoidal-population.md) relative to the reference size. Over $n \ge 1$ discrete generations, the harmonic mean of the generation sizes is at most their geometric and arithmetic means and approximates the inbreeding effective size within explicit bounds, as stated on [effective population size under fluctuating population size](../../effective-population-size/effective-size-under-fluctuating-population-size.md). The genealogical counterpart for randomly fluctuating sizes, where fast fluctuations average to the stationary harmonic mean and fluctuations on the coalescent time scale give no effective size, is the [coalescent effective size under random population-size fluctuations](../../effective-population-size/coalescent-effective-size-under-random-population-size-fluctuations.md).

## Depends on

- [Effective population size under fluctuating population size](../../effective-population-size/effective-size-under-fluctuating-population-size.md)
- [Time-changed neutral diffusion under deterministic population-size change: construction and fixation](../../diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/time-changed-neutral-diffusion-under-determinist.md)

## Proof depends on

None; the steps are listed under Expansion.

## Expansion

1. The clock at cycle ends, $A(kT_0) = kT_0/\nu_H$, for continuous, positive and periodic $\nu$, with a settled source stating it for general periodic sizes (for the sinusoidal size, the page linked above gives the long-run harmonic average of the size).
2. Separate target: the cycle-end equality in law of $(X_{kT_0})_{k \ge 0}$ and $(Y_{kT_0/\nu_H})_{k \ge 0}$ for every period, from $X = Y \circ A$ and item 1, with the statistics it preserves (laws at cycle ends, long-run decay rates of heterozygosity) and those it does not preserve in general (timing within a cycle, or a history that is not repeated, such as a single recent bottleneck).

## Sources

- S. Wright, Size of population and breeding structure in relation to evolution, Science 87 (1938), 430–431 (not read; unverified).
- A. Eriksson, B. Mehlig, M. Rafajlovic and S. Sagitov, The total branch length of sample genealogies in populations of variable size, Genetics 186 (2010), 601–611, Equations 1, 4 and 37 (the long-run harmonic average as effective size, and its value for a sinusoidal size). <https://doi.org/10.1534/genetics.110.117135>
