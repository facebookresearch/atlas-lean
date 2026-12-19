# Rank invariance of strategy abundance under the Fermi imitation rule

**Model.** A well-mixed population of $N$ individuals plays a game with strategies $1, \dots, d$. In the pairwise comparison (imitation) process, a random focal individual with payoff $\pi_f$ compares itself with a random model individual with payoff $\pi_m$ and adopts the model's strategy with probability $f\big(\beta(\pi_m - \pi_f)\big)$, where $\beta \ge 0$ is the selection intensity and $f : \mathbb R \to [0,1]$ is a strictly increasing imitation function. Let $\rho_{ij}(\beta)$ be the fixation probability of a single $i$-mutant in a resident $j$ population under the imitation process without mutation. For a uniform mutation kernel with mutation probability $\mu\in(0,1]$, define the reduced Markov chain on the $d$ monomorphic states that moves from the state where all individuals play $j$ to the state where all play $i \ne j$ with probability $(\mu/d)\,\rho_{ij}(\beta)$, and stays with probability $1 - (\mu/d)\sum_{i \ne j}\rho_{ij}(\beta)$. The abundances of the strategies are the stationary distribution of this chain, which is unique when all transitions between the monomorphic states are possible, and they rank the strategies.

**Two strategies.** For $d = 2$ let $\Delta\pi_j = \pi_1(j) - \pi_2(j)$ be the payoff difference when $j$ individuals play strategy 1. The abundance of strategy 1 exceeds that of strategy 2 iff $\rho_{12} > \rho_{21}$, and

$$\frac{\rho_{12}}{\rho_{21}} = \prod_{j=1}^{N-1} \frac{f(\beta\,\Delta\pi_j)}{f(-\beta\,\Delta\pi_j)} .$$

**Proposition (Fermi rule).** If $f(x) = 1/(1 + e^{-x})$, then $f(x)/f(-x) = e^{x}$ and

$$\frac{\rho_{12}}{\rho_{21}} = \exp\Big(\beta \sum_{j=1}^{N-1} \Delta\pi_j\Big),$$

so for every $\beta > 0$ strategy 1 is more abundant iff $\sum_{j=1}^{N-1}\Delta\pi_j > 0$. The ranking obtained under weak selection ($\beta \to 0$) is therefore the ranking for every positive selection intensity (at $\beta=0$ the two abundances are equal), for any two-strategy game, pairwise or multiplayer.

**Failure in general.** There are strictly increasing imitation functions, such as the rescaled error function $f(x) = (1 + \operatorname{erf} x)/2$, for which the ratio $f(x)/f(-x)$ is not an exponential, the sign of $\log(\rho_{12}/\rho_{21}) = \sum_j \log\{f(\beta\Delta\pi_j)/f(-\beta\Delta\pi_j)\}$ changes with $\beta$ in some multiplayer two-strategy game, and the weak-selection criterion differs from the strong-selection one. With three strategies, let $f$ be twice continuously differentiable with $f'(x) > 0$ for every $x$, $f(x) \to 0$ as $x \to -\infty$ and $f(x) \to 1$ as $x \to \infty$ (the assumptions of the source's Methods). Then for every $\beta^* \in (0, \infty)$ and large enough $N$ there is a $3 \times 3$ game whose stationary distribution is uniform at $\beta = 0$ and as $\beta \to \infty$ and in which at least two strategies change rank at $\beta^*$.

## Expansion

For a birth–death chain on $j \in \{0, \dots, N\}$ with transition ratio $T^-_j/T^+_j = f(-\beta\Delta\pi_j)/f(\beta\Delta\pi_j)$, the fixation probability of a single mutant is $\rho = \big(1 + \sum_{k=1}^{N-1}\prod_{j=1}^{k} T^-_j/T^+_j\big)^{-1}$, and the ratio of the two fixation probabilities telescopes to the product above. With two monomorphic states the stationary distribution is $(\rho_{12}, \rho_{21})/(\rho_{12}+\rho_{21})$. The Fermi identity turns the product into an exponential of a $\beta$-independent sum. For $d \ge 3$ the stationary distribution is a rational function of all pairwise fixation probabilities, so no single sign controls the ranking; the construction exploits that when numerator and denominator products both tend to $0$ as $\beta$ grows, derivatives of $f$ far from $0$ decide the comparison.

## Remarks

The source's claims beyond the statement above. For a small mutation probability $\mu$, the source approximates the imitation process with mutation by the reduced chain above, citing earlier work for that approximation (Methods; Supporting Information, Section 2). Its Monte Carlo estimates find rank changes common in random games whose payoff entries are drawn from a Gaussian or a uniform distribution (Results, Figures 3 and 4).

## Sources

- B. Wu, J. García, C. Hauert, A. Traulsen, "Extrapolating weak selection in evolutionary games", PLoS Computational Biology 9 (2013) e1003381, Results ("Games with two strategies", Figure 2; "Games with three strategies", Theorem 1 with proof by construction in the Supporting Information, Section 4; random games, Figures 3 and 4), Methods (assumptions on $f$; embedded Markov chain under rare mutations) and Supporting Information (Text S1), §§2–5 (§2, the transition matrix, Eq. (2); §3, the error function; §§4–5, the construction and proof for Theorem 1), <https://doi.org/10.1371/journal.pcbi.1003381> (PMC3854678).
