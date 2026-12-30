# Speed of the mutant wave in the driver-accumulation model

This page asks how fast the cells of a large population move up the error classes, the classes of cells by their number of mutated driver genes, when every driver mutation is advantageous.

Consider the [driver-accumulation Wright–Fisher model](driver-accumulation-wright-fisher-model.md) with $d$ susceptible driver genes, per-gene mutation probability $u$ per cell division and selective advantage $s > 0$ per driver mutation, with $ud \ll s$, and measure time $t$ in generations. The population has constant size $N$, and $N$ is large.

**Approximation.** After a short initial phase, the distribution of cells over the error classes is approximately a Gaussian with mean $vt$ and constant variance $\sigma^2$, travelling towards higher error classes with speed $v = s\sigma^2$ classes per generation, and

$$v \approx \frac{2 s \log N}{\big(\log \frac{s}{ud}\big)^2}.$$

## Depends on

- [Driver-accumulation Wright–Fisher model](driver-accumulation-wright-fisher-model.md)
- [Error Class](error-class.md)

## Proof depends on

- [Driver-accumulation Wright–Fisher model](driver-accumulation-wright-fisher-model.md)

## Remarks

**The source's claims beyond the statement above.** In the limit $N \to \infty$, a replicator equation gives a Poisson distribution for the class frequencies, with parameter $\lambda = ud(e^{st} - 1)/s$, whose variance increases over time, in contrast with the simulations: in the replicator equation, higher-order mutants with high fitness are generated instantaneously. (Beerenwinkel et al. 2007, Methods, "Analytical approximation")

## Sources

- N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu, B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS Computational Biology 3(11) (2007), e225, Methods ("Analytical approximation") and Protocol S1, Section III ("Wave-like solution"), <https://doi.org/10.1371/journal.pcbi.0030225>, PMCID: PMC2065895.
