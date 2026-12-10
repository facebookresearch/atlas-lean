# Persistence in SAS-CFF under polymorphism

This page treats Gillespie's SAS-CFF model with demography, a diploid one-locus population whose alleles add random contributions to a physiological activity, when the log-fitness function is concave ($\gamma < 0$). It asks when the population and all its alleles persist and when the population dies out.

**Model.** A diploid, randomly mating population with discrete generations has $k$ alleles at one locus with frequencies $X(t) \in \Delta$ (the probability simplex) and density $N(t)$. Allele $i$ contributes $Y_i(t)$ additively to a physiological activity, and genotype $A_iA_j$ has low-density fitness $\phi\big((Y_i + Y_j)/2\big)$ for a $C^3$ function $\phi$. With $W_i = \sum_j X_j\,\phi\big((Y_i + Y_j)/2\big)$, $W = \sum_i X_i W_i$ and a density-dependent factor $f$ with $f(0) = 1$, $f(N) \to 0$ as $N \to \infty$,

$$N(t+1) = N(t)\, W(X(t), Y(t))\, f(N(t)), \qquad X_i(t+1) = X_i(t)\,\frac{W_i(X(t), Y(t))}{W(X(t), Y(t))}.$$

Small symmetric fluctuations: $Y_i(t) = 1 + \varepsilon^2\mu + \varepsilon\sigma Z_i(t)$ with a small scale $\varepsilon > 0$, a real mean shift $\mu$, $\sigma > 0$ and $(Z(t))_t$ i.i.d. in time, $\mathbb{E} Z_i = 0$, $\operatorname{Var} Z_i = 1$, $\operatorname{Corr}(Z_i, Z_j) = \rho \in [-1/(k-1), 1)$. Normalize $\phi(1) = \phi'(1) = 1$ and let $\gamma = (\log\phi)''(1) = \phi''(1) - 1$; $\gamma < 0$ for concave or mildly convex fitness. Assume (A1) each $Y_i(t)$ takes values in a fixed compact interval $[a, b]$ with probability one (equivalently, the $Z_i(t)$ are bounded), so $\log\phi$ is uniformly bounded on the support of $Y_i(t)$ and fitnesses remain strictly positive, and (A2) there exists $K > 0$ such that $N(t)$ enters and remains in $[0, K]$ with probability one.

**Growth rate at low density.** A resident state is an ergodic stationary solution $\hat X(t)$ of the allele-frequency dynamics; it is the polymorphic ergodic state when $\hat X_i(t) > 0$ for all $k$ alleles. The population's growth rate at low density on it is $r_N = \mathbb{E}\big[\log W(\hat X(t), Y(t))\big]$; for $\gamma < 0$,

$$r_N = \varepsilon^2\Big(\mu + \frac{\sigma^2\gamma}{2} + \frac{\sigma^2\gamma(\gamma - 1)(1 - \rho)}{2(1 - 2\gamma)}\Big(1 - \frac1k\Big)\Big) + O(\varepsilon^3)$$

([Polymorphic population growth rate in SAS-CFF](polymorphic-population-growth-rate-in-sas-cff.md)).

**Persistence.** Let $\Delta_0$ be the set where some allele is absent and $S_0 = \Delta \times \{0\}$ the set where $N = 0$. For $\mathcal{E} = S_0$ or $\mathcal{E} = \Delta_0 \times [0, \infty)$ (written $\Delta_0$), the dynamics $(X(t), N(t))$ are $\mathcal{E}$-stochastically persistent when, started outside $\mathcal{E}$, both $\lim_{t\to\infty}\mathbb{P}[\operatorname{dist}((X(t), N(t)), \mathcal{E}) \le \delta] \to 0$ as $\delta \to 0$ (persistence in probability) and, with probability one, the long-run fraction of generations $t \le T$ with $\operatorname{dist}((X(t), N(t)), \mathcal{E}) \le \delta$ tends to $0$ as $\delta \to 0$ (almost-sure persistence).

**Theorem.** Let $\varepsilon > 0$ be sufficiently small and $\gamma < 0$. Then if $r_N > 0$ the population and all alleles persist ($S_0$- and $\Delta_0$-stochastically persistent), and if $r_N < 0$ then $N(t) \to 0$ almost surely.

## Depends on

- [Directional selection, overdominance and underdominance at one locus](../../one-locus-selection-dynamics/one-locus-viability-selection-regimes.md)
- [Polymorphic population growth rate in SAS-CFF](polymorphic-population-growth-rate-in-sas-cff.md)

## Proof depends on

- [Invasion rate of a rare allele in SAS-CFF](invasion-rate-of-a-rare-allele-in-sas-cff.md)
- [Polymorphic population growth rate in SAS-CFF](polymorphic-population-growth-rate-in-sas-cff.md)

## Expansion

Stochastic persistence follows from positivity of the invasion growth rates $r = \lim_t t^{-1}\log(\cdot)$ of rare alleles and of the population at low density, computed on ergodic stationary resident states (the law of large numbers for ergodic sequences).

## Sources

- Sebastian J. Schreiber, *When do factors promoting genetic diversity also promote population persistence? A demographic perspective on Gillespie's SAS-CFF model*, Theor. Popul. Biol. 133 (2020), 141–149. <https://doi.org/10.1016/j.tpb.2019.07.013> Theorem 3.3. Locators use the numbering of the preprint, titled *When do factors promoting balanced selection also promote population persistence? A demographic perspective on Gillespie's SAS-CFF model*, arXiv:1902.03507.
