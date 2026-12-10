# Maintenance or fixation of alleles in SAS-CFF

In Gillespie's SAS-CFF model with demography, alleles at one diploid locus add random contributions to a physiological activity that is turned into fitness. This page asks when environmental fluctuations keep all alleles at the locus in the population and when one allele instead takes over.

**Model.** A diploid, randomly mating population with discrete generations has $k$ alleles at one locus with frequencies $X(t) \in \Delta$ (the probability simplex) and density $N(t)$. Allele $i$ contributes $Y_i(t)$ additively to a physiological activity, and genotype $A_iA_j$ has low-density fitness $\phi\big((Y_i + Y_j)/2\big)$ for a $C^3$ function $\phi$. With $W_i = \sum_j X_j\,\phi\big((Y_i + Y_j)/2\big)$, $W = \sum_i X_i W_i$ and a density-dependent factor $f$ with $f(0) = 1$, $f(N) \to 0$ as $N \to \infty$,

$$N(t+1) = N(t)\, W(X(t), Y(t))\, f(N(t)), \qquad X_i(t+1) = X_i(t)\,\frac{W_i(X(t), Y(t))}{W(X(t), Y(t))}.$$

Small symmetric fluctuations: $Y_i(t) = 1 + \varepsilon^2\mu + \varepsilon\sigma Z_i(t)$ with a small scale $\varepsilon > 0$, a real mean shift $\mu$, $\sigma > 0$ and $(Z(t))_t$ i.i.d. in time, $\mathbb{E} Z_i = 0$, $\operatorname{Var} Z_i = 1$, $\operatorname{Corr}(Z_i, Z_j) = \rho \in [-1/(k-1), 1)$. Normalize $\phi(1) = \phi'(1) = 1$ and let $\gamma = (\log\phi)''(1) = \phi''(1) - 1$; $\gamma < 0$ for concave or mildly convex fitness. Assume (A1) each $Y_i(t)$ takes values in a fixed compact interval $[a, b]$ with probability one (equivalently, the $Z_i(t)$ are bounded), so $\log\phi$ is uniformly bounded on the support of $Y_i(t)$ and fitnesses remain strictly positive, and (A2) there exists $K > 0$ such that $N(t)$ enters and remains in $[0, K]$ with probability one.

**Persistence and fixation.** Let $\Delta_0$ be the set where some allele is absent. The allele frequencies are $\Delta_0$-stochastically persistent when, started outside $\Delta_0$, both $\lim_{t\to\infty}\mathbb{P}[\operatorname{dist}(X(t), \Delta_0) \le \delta] \to 0$ as $\delta \to 0$ (persistence in probability) and, with probability one, the long-run fraction of generations $t \le T$ with $\operatorname{dist}(X(t), \Delta_0) \le \delta$ tends to $0$ as $\delta \to 0$ (almost-sure persistence). Allele $i$ fixes when $X_i(t) \to 1$ as $t \to \infty$.

**Theorem.** Let $\varepsilon > 0$ be sufficiently small. If $\gamma < 0$, the allele frequencies are $\Delta_0$-stochastically persistent (all $k$ alleles are maintained). If $\gamma > 0$, one allele fixes with probability one, and each allele present initially fixes with positive probability.

## Depends on

- [Directional selection, overdominance and underdominance at one locus](../../one-locus-selection-dynamics/one-locus-viability-selection-regimes.md)

## Proof depends on

- [Invasion rate of a rare allele in SAS-CFF](invasion-rate-of-a-rare-allele-in-sas-cff.md)

## Expansion

Stochastic persistence follows from positivity of the invasion growth rates $r = \lim_t t^{-1}\log(\cdot)$ of rare alleles, computed on ergodic stationary resident states (the law of large numbers for ergodic sequences).

## Sources

- Sebastian J. Schreiber, *When do factors promoting genetic diversity also promote population persistence? A demographic perspective on Gillespie's SAS-CFF model*, Theor. Popul. Biol. 133 (2020), 141–149. <https://doi.org/10.1016/j.tpb.2019.07.013> Theorem 3.1. Locators use the numbering of the preprint, titled *When do factors promoting balanced selection also promote population persistence? A demographic perspective on Gillespie's SAS-CFF model*, arXiv:1902.03507.
