# Waiting time to the first k-fold mutant in a growing population

This page asks how the waiting time for the first cell with $k$ mutated driver genes changes when the population grows exponentially, as an adenoma does, instead of keeping a constant size.

Consider the [driver-accumulation Wright–Fisher model](driver-accumulation-wright-fisher-model.md) with $d$ susceptible driver genes, per-gene mutation probability $u$ per cell division and selective advantage $s > 0$ per driver mutation, with $ud \ll s$, and measure time $t$ in generations. The population grows exponentially from the initial size $N_{\mathrm{init}} = N(0)$ to the final size $N_{\mathrm{fin}} = N(t_k)$, where $t_k$ is the time at which the first cell with $k$ driver mutations appears.

**Approximation.** The expected waiting time equals that of a constant population of size $N = \sqrt{N_{\mathrm{init}} N_{\mathrm{fin}}}$, the geometric mean of the initial and final sizes, so

$$t_k \approx \frac{k \big(\log \frac{s}{ud}\big)^2}{s \log (N_{\mathrm{init}} N_{\mathrm{fin}})}. \qquad (1)$$

## Depends on

- [Driver-accumulation Wright–Fisher model](driver-accumulation-wright-fisher-model.md)
- [The waiting time to cancer](../../waiting-time.md)
- [Waiting time to the first k-fold mutant at constant population size](waiting-time-to-the-first-k-fold-mutant-at-constant-population-size.md)

## Proof depends on

- [Speed of the mutant wave in the driver-accumulation model](speed-of-the-mutant-wave-in-the-driver-accumulation-model.md)

## Remarks

**The source's claims beyond the statement above.** The approximation (1) is linear in $k$ and matches the observed behaviour of the Wright–Fisher process closely as long as $s > 0$. (Beerenwinkel et al. 2007, Results, Figures 3–5 and S2)

The average waiting time decreases roughly as $1/s$, while the mutation rate and the size of the population at risk contribute only logarithmically. (Beerenwinkel et al. 2007, Discussion)

The simulations suggest that, for $k = 20$ of $d = 100$ susceptible genes, a mutation rate of $10^{-7}$ per gene per cell division and a 1% selective advantage per mutation, cancer might develop within 5 to 15 years in an adenoma of $10^7$ to $10^9$ cells. (Beerenwinkel et al. 2007, Results, Figure 4A)

## Sources

- N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu, B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS Computational Biology 3(11) (2007), e225, Results (Equation 1), Methods ("Analytical approximation") and Protocol S1, Section IV ("Growing population"), <https://doi.org/10.1371/journal.pcbi.0030225>, PMCID: PMC2065895.
