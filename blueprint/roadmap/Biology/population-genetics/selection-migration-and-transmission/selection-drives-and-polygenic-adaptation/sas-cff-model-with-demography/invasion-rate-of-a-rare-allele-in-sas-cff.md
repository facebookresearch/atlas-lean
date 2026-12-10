# Invasion rate of a rare allele in SAS-CFF

This page concerns Gillespie's SAS-CFF model with demography, a diploid one-locus population whose alleles add random contributions to a physiological activity. It asks how fast an allele missing from the resident population grows while rare, to leading order in the size of the environmental fluctuations.

**Model.** A diploid, randomly mating population with discrete generations has $k$ alleles at one locus with frequencies $X(t) \in \Delta$ (the probability simplex) and density $N(t)$. Allele $i$ contributes $Y_i(t)$ additively to a physiological activity, and genotype $A_iA_j$ has low-density fitness $\phi\big((Y_i + Y_j)/2\big)$ for a $C^3$ function $\phi$. With $W_i = \sum_j X_j\,\phi\big((Y_i + Y_j)/2\big)$, $W = \sum_i X_i W_i$ and a density-dependent factor $f$ with $f(0) = 1$, $f(N) \to 0$ as $N \to \infty$,

$$N(t+1) = N(t)\, W(X(t), Y(t))\, f(N(t)), \qquad X_i(t+1) = X_i(t)\,\frac{W_i(X(t), Y(t))}{W(X(t), Y(t))}.$$

Small symmetric fluctuations: $Y_i(t) = 1 + \varepsilon^2\mu + \varepsilon\sigma Z_i(t)$ with a small scale $\varepsilon > 0$, a real mean shift $\mu$, $\sigma > 0$ and $(Z(t))_t$ i.i.d. in time, $\mathbb{E} Z_i = 0$, $\operatorname{Var} Z_i = 1$, $\operatorname{Corr}(Z_i, Z_j) = \rho \in [-1/(k-1), 1)$. Normalize $\phi(1) = \phi'(1) = 1$ and let $\gamma = (\log\phi)''(1) = \phi''(1) - 1$; $\gamma < 0$ for concave or mildly convex fitness.

**Growth rate of a missing allele.** A resident state is an ergodic stationary solution $\hat X(t)$ of the allele-frequency dynamics. The resident dynamics support $\ell$ alleles when exactly $\ell$ of the $\hat X_i(t)$ are positive, and allele $i$ is missing when $\hat X_i(t) = 0$. The realized per-capita growth rate of a missing allele $i$ is $r_i = \mathbb{E}\big[\log\big(W_i(\hat X(t), Y(t))/W(\hat X(t), Y(t))\big)\big]$, the almost-sure limit of $t^{-1}\log X_i(t)$ for its frequency linearized at $\hat X$.

**Lemma.** Let $\varepsilon > 0$ be sufficiently small. If the resident dynamics support $\ell < k$ alleles, a missing allele has realized per-capita growth rate $r_i = -\varepsilon^2\frac{\sigma^2(1 - \rho)\gamma}{4\ell} + O(\varepsilon^3)$.

## Depends on

- [Directional selection, overdominance and underdominance at one locus](../../one-locus-selection-dynamics/one-locus-viability-selection-regimes.md)

## Proof depends on

None.

## Expansion

The invasion growth rate $r = \lim_t t^{-1}\log(\cdot)$ of a rare allele is computed on ergodic stationary resident states (the law of large numbers for ergodic sequences). A second-order Taylor expansion of $\log(W_i/W)$ in $\varepsilon$ around $Y \equiv 1$ gives the rate of a missing allele: its mean is proportional to $-\gamma(1 - \rho)\sigma^2$, the variance of the allelic contrasts, so concave log-fitness rewards rarity.

## Sources

- Sebastian J. Schreiber, *When do factors promoting genetic diversity also promote population persistence? A demographic perspective on Gillespie's SAS-CFF model*, Theor. Popul. Biol. 133 (2020), 141–149. <https://doi.org/10.1016/j.tpb.2019.07.013> Lemma 3.1. Locators use the numbering of the preprint, titled *When do factors promoting balanced selection also promote population persistence? A demographic perspective on Gillespie's SAS-CFF model*, arXiv:1902.03507.
