# Detailed Balance of Swendsen-Wang via the Edwards-Sokal Coupling

The Edwards-Sokal joint measure on Potts spins and bonds has the Potts Gibbs measure and the Fortuin-Kasteleyn random-cluster measure as marginals, and the Swendsen-Wang algorithm is its alternating Gibbs sampler, hence reversible and ergodic for the Potts measure.

Let $G = (V,E)$ be a finite graph, $q \ge 2$ an integer, $J > 0$, $\beta > 0$, and $p = 1 - e^{-\beta J} \in (0,1)$. The ferromagnetic $q$-state Potts measure on $\Sigma = \{1,\dots,q\}^V$ is

$$
\pi(\sigma) = \frac{1}{Z_{\mathrm{P}}}\exp\!\left(\beta J\sum_{\{i,j\}\in E}\delta(\sigma_i,\sigma_j)\right).
$$

The Edwards-Sokal measure on $\Sigma\times\{0,1\}^E$ is

$$
\mu(\sigma,\omega) = \frac{1}{Z_{\mathrm{ES}}}\prod_{e = \{i,j\}\in E}\Big[(1-p)\,\delta(\omega_e,0) + p\,\delta(\omega_e,1)\,\delta(\sigma_i,\sigma_j)\Big].
$$

Then:

1. the $\sigma$-marginal of $\mu$ is $\pi$;
2. the $\omega$-marginal of $\mu$ is the random-cluster measure $\phi(\omega) \propto p^{|\omega|}(1-p)^{|E| - |\omega|}q^{k(\omega)}$, where $|\omega| = \sum_e\omega_e$ and $k(\omega)$ is the number of connected components of the spanning subgraph $(V,\{e : \omega_e = 1\})$, isolated vertices included;
3. given $\sigma$, the bonds $\omega_e$ are independent with $\omega_e = 1$ with probability $p$ if $\sigma_i = \sigma_j$ and $0$ otherwise; given $\omega$, the spins are constant on each cluster of $\omega$, with independent uniform colors on distinct clusters;
4. the Swendsen-Wang kernel $K(\sigma,\sigma') = \sum_{\omega}\mu(\omega\mid\sigma)\,\mu(\sigma'\mid\omega)$ satisfies detailed balance $\pi(\sigma)K(\sigma,\sigma') = \pi(\sigma')K(\sigma',\sigma)$, and $K(\sigma,\sigma') > 0$ for all $\sigma,\sigma' \in \Sigma$; hence $K^n(\sigma,\cdot) \to \pi$ in total variation as $n\to\infty$ for every $\sigma$.

## Context

Cluster algorithms dramatically reduce critical slowing down in Monte Carlo simulation of lattice models used for phase transitions and adsorption. The Edwards-Sokal coupling gives the clean probabilistic explanation of why Swendsen-Wang is correct and connects Potts models to percolation.

## Depends on

None.

## Proof depends on

None.

## Expansion

Summing over $\omega_e$ edge by edge gives the factor $(1-p) + p\,\delta(\sigma_i,\sigma_j) = e^{-\beta J(1-\delta(\sigma_i,\sigma_j))}$, which is proportional to the Potts weight. Summing over $\sigma$ for fixed $\omega$, the constraint forces spins to be constant on clusters, giving $q^{k(\omega)}$ colorings and the random-cluster weight. The conditional laws follow by factorizing $\mu$. Detailed balance is the data-augmentation identity $\pi(\sigma)K(\sigma,\sigma') = \sum_\omega\mu(\sigma,\omega)\mu(\sigma',\omega)/\phi(\omega)$, which is symmetric in $(\sigma,\sigma')$. Positivity uses the empty configuration $\omega \equiv 0$, which has conditional probability at least $(1-p)^{|E|} > 0$ and then makes $\sigma'$ uniform on $\Sigma$; convergence follows from the Perron-Frobenius theorem for positive stochastic matrices. Prerequisites include finite Markov chain convergence theory and connected-component counting on finite graphs.

## Sources

- [R. H. Swendsen, J.-S. Wang, Nonuniversal critical dynamics in Monte Carlo simulations, Phys. Rev. Lett. 58 (1987) 86-88](https://doi.org/10.1103/PhysRevLett.58.86)
- [R. G. Edwards, A. D. Sokal, Generalization of the Fortuin-Kasteleyn-Swendsen-Wang representation and Monte Carlo algorithm, Phys. Rev. D 38 (1988) 2009-2012](https://doi.org/10.1103/PhysRevD.38.2009)
