# Waiting time to the first k-fold mutant at constant population size

This page asks how long a population of constant size takes to produce its first cell with $k$ mutated driver genes, the cancer phenotype of the model.

Consider the [driver-accumulation Wright–Fisher model](driver-accumulation-wright-fisher-model.md) with $d$ susceptible driver genes, per-gene mutation probability $u$ per cell division and selective advantage $s > 0$ per driver mutation, with $ud \ll s$, and measure time $t$ in generations. The population has constant size $N$, and $N$ is large.

**Approximation.** The expected waiting time until the first cell with $k$ driver mutations appears is

$$t_k \approx \frac{k \big(\log \frac{s}{ud}\big)^2}{2 s \log N}.$$

## Depends on

- [Driver-accumulation Wright–Fisher model](driver-accumulation-wright-fisher-model.md)
- [Error Class](error-class.md)
- [The waiting time to cancer](../../waiting-time.md)
- [Speed of the mutant wave in the driver-accumulation model](speed-of-the-mutant-wave-in-the-driver-accumulation-model.md)

## Proof depends on

- [Speed of the mutant wave in the driver-accumulation model](speed-of-the-mutant-wave-in-the-driver-accumulation-model.md)

## Sources

- N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu, B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS Computational Biology 3(11) (2007), e225, Methods ("Analytical approximation") and Protocol S1, Section III ("Wave-like solution"), <https://doi.org/10.1371/journal.pcbi.0030225>, PMCID: PMC2065895.
