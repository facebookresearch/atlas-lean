# Rank invariance of strategy abundance under the Fermi imitation rule

**Model.** A well-mixed population of $N \ge 1$ individuals plays a game with two strategies. In the pairwise comparison (imitation) process a focal individual with payoff $\pi_f$ adopts the strategy of a model individual with payoff $\pi_m$ with probability $f\big(\beta(\pi_m - \pi_f)\big)$, for an imitation function $f$ and a selection intensity $\beta \in \mathbb R$. When $k$ of the $N$ individuals are mutants with payoff advantage $\Delta(k)$ over the residents, the number of mutants goes [up](../up-step.md) by one with weight $T^+(k) = \frac{k}{N}\,\frac{N-k}{N}\,f(\beta\Delta(k))$ and [down](../down-step.md) by one with weight $T^-(k) = \frac{k}{N}\,\frac{N-k}{N}\,f(-\beta\Delta(k))$, and a single mutant fixes with probability given by the [fixation formula](../fixation.md)

$$\rho = \Big(1 + \sum_{k=1}^{N-1} \prod_{m=1}^{k} \frac{T^-(m)}{T^+(m)}\Big)^{-1}.$$

Let $\Delta\pi_j = \pi_1(j) - \pi_2(j)$, for any real numbers $\pi_1(j), \pi_2(j)$, be the payoff difference when $j$ individuals play strategy 1, and let $\rho_{12}$ be the fixation formula with $\Delta(k) = \Delta\pi_k$ (a single strategy-1 mutant) and $\rho_{21}$ the one with $\Delta(k) = -\Delta\pi_{N-k}$ (a single strategy-2 mutant). With rare mutations, of probability $0 < \mu \le 1$, the population follows the [embedded chain](../embedded-chain.md) on its two monomorphic states: from the state where all play $j$, a single mutant of the other strategy $i$ arises with probability $\mu/2$ and fixes with probability $\rho_{ij}$. Its stationary distributions $x = (x_1, x_2)$ give the abundances of the two strategies.

**Two strategies.** If $f(x) > 0$ for every $x$, then for every $\beta$

$$\frac{\rho_{12}}{\rho_{21}} = \prod_{j=1}^{N-1} \frac{f(\beta\,\Delta\pi_j)}{f(-\beta\,\Delta\pi_j)}, \qquad \log\frac{\rho_{12}}{\rho_{21}} = \sum_{j=1}^{N-1} \log\frac{f(\beta\,\Delta\pi_j)}{f(-\beta\,\Delta\pi_j)},$$

the embedded chain has exactly one stationary distribution, $x = (\rho_{12}, \rho_{21})/(\rho_{12} + \rho_{21})$, and strategy 1 is the more abundant, $x_1 > x_2$, iff $\rho_{12} > \rho_{21}$.

**Proposition (Fermi rule).** The Fermi function $f(x) = 1/(1 + e^{-x})$ has $f(x)/f(-x) = e^{x}$. For it, with $\Sigma = \sum_{j=1}^{N-1}\Delta\pi_j$, and for every $\beta$,

$$\frac{\rho_{12}}{\rho_{21}} = e^{\beta\Sigma},$$

and the stationary distribution is $x = \big(f(\beta\Sigma), f(-\beta\Sigma)\big)$. So for every $\beta > 0$, strategy 1 is the more abundant iff $\Sigma > 0$, the two are equally abundant iff $\Sigma = 0$, and strategy 2 is the more abundant iff $\Sigma < 0$: the ranking is the same at every selection intensity $\beta > 0$. The difference $f(\beta\Sigma) - f(-\beta\Sigma)$ of the two abundances has derivative $\Sigma/2$ at $\beta = 0$, so the weak-selection ranking, given by the sign of this derivative, is the ranking at every $\beta > 0$.

## Sources

- B. Wu, J. García, C. Hauert, A. Traulsen, "Extrapolating weak selection in evolutionary games", PLoS Computational Biology 9 (2013) e1003381, Results ("Games with two strategies", Figure 2; "Games with three strategies", Theorem 1 with proof by construction in the Supporting Information, Section 4; random games, Figure 3) and Methods (embedded Markov chain under rare mutations), <https://doi.org/10.1371/journal.pcbi.1003381> (PMC3854678).
