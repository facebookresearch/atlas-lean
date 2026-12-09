# Polymorphic population growth rate in SAS-CFF

This page treats Gillespie's SAS-CFF model with demography, a diploid one-locus population whose alleles add random contributions to a physiological activity, when the log-fitness function is concave ($\gamma < 0$) and all alleles are present. It computes the population's per-capita growth rate at low density to leading order in the fluctuations.

**Model.** A diploid, randomly mating population with discrete generations has $k$ alleles at one locus with frequencies $X(t) \in \Delta$ (the probability simplex) and density $N(t)$. Allele $i$ contributes $Y_i(t)$ additively to a physiological activity, and genotype $A_iA_j$ has low-density fitness $\phi\big((Y_i + Y_j)/2\big)$ for a $C^3$ function $\phi$. With $W_i = \sum_j X_j\,\phi\big((Y_i + Y_j)/2\big)$, $W = \sum_i X_i W_i$ and a density-dependent factor $f$ with $f(0) = 1$, $f(N) \to 0$ as $N \to \infty$,

$$N(t+1) = N(t)\, W(X(t), Y(t))\, f(N(t)), \qquad X_i(t+1) = X_i(t)\,\frac{W_i(X(t), Y(t))}{W(X(t), Y(t))}.$$

Small symmetric fluctuations: $Y_i(t) = 1 + \varepsilon^2\mu + \varepsilon\sigma Z_i(t)$ with a small scale $\varepsilon > 0$, a real mean shift $\mu$, $\sigma > 0$ and $(Z(t))_t$ i.i.d. in time, $\mathbb{E} Z_i = 0$, $\operatorname{Var} Z_i = 1$, $\operatorname{Corr}(Z_i, Z_j) = \rho \in [-1/(k-1), 1)$. Normalize $\phi(1) = \phi'(1) = 1$ and let $\gamma = (\log\phi)''(1) = \phi''(1) - 1$; $\gamma < 0$ for concave or mildly convex fitness.

**Growth rate at low density.** A resident state is an ergodic stationary solution $\hat X(t)$ of the allele-frequency dynamics; it is the polymorphic ergodic state when $\hat X_i(t) > 0$ for all $k$ alleles. The population's growth rate at low density on it is $r_N = \mathbb{E}\big[\log W(\hat X(t), Y(t))\big]$, the almost-sure limit of $t^{-1}\log N(t)$ for the density dynamics linearized at $N = 0$.

**Lemma.** Let $\varepsilon > 0$ be sufficiently small. If $\gamma < 0$, the population's growth rate at low density on the polymorphic ergodic state is

$$r_N = \varepsilon^2\Big(\mu + \frac{\sigma^2\gamma}{2} + \frac{\sigma^2\gamma(\gamma - 1)(1 - \rho)}{2(1 - 2\gamma)}\Big(1 - \frac1k\Big)\Big) + O(\varepsilon^3).$$

The last term is positive when $\gamma < 0$ and grows with the number of alleles $k$ and with $1 - \rho$: the same environmental fluctuations that maintain genetic diversity also raise the population growth rate, so allelic diversity can be necessary for persistence.

## Depends on

- [Directional selection, overdominance and underdominance at one locus](../../one-locus-selection-dynamics/one-locus-viability-selection-regimes.md)

## Proof depends on

None.

## Expansion

The population rate $r_N = \mathbb{E}\log W$ on the resident state gains from the reduced variance of mean fitness when $k$ alleles average independent fluctuations, a portfolio effect that offsets the classical variance penalty $\sigma^2\gamma/2$.

## Sources

- Sebastian J. Schreiber, *When do factors promoting genetic diversity also promote population persistence? A demographic perspective on Gillespie's SAS-CFF model*, Theor. Popul. Biol. 133 (2020), 141–149. <https://doi.org/10.1016/j.tpb.2019.07.013> Lemma 3.3. Locators use the numbering of the preprint, titled *When do factors promoting balanced selection also promote population persistence? A demographic perspective on Gillespie's SAS-CFF model*, arXiv:1902.03507.
