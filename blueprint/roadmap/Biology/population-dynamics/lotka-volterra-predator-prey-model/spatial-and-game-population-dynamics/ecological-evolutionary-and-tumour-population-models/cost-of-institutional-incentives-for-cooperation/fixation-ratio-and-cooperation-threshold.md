# Fixation ratio and cooperation threshold

This page concerns a finite well-mixed population of cooperators and defectors in which an institution offers an incentive of size $\theta$. It asks how the fixation probabilities of the two strategies compare and how large $\theta$ must be for cooperation to reach a prescribed long-run frequency.

**Model.** A well-mixed population of $N \ge 2$ players, each a cooperator (C) or defector (D), plays a cooperation dilemma; with $j$ cooperators let $\Pi_C(j), \Pi_D(j)$ be the average payoffs and $\delta = \Pi_C(j) - \Pi_D(j)$. For the donation game (benefit $B >$ cost $c$) and the public goods game (group size $n$, multiplier $1 < r < n$, contribution $c$),

$$\delta_{\mathrm{DG}} = -\Big(c + \frac{B}{N-1}\Big), \qquad \delta_{\mathrm{PGG}} = -c\Big(1 - \frac{r(N-n)}{n(N-1)}\Big),$$

both negative and independent of $j$. An institution raises each cooperator's payoff by $\theta$ (reward) or lowers each defector's payoff by $\theta$ (punishment). Strategies update by the pairwise-comparison (Fermi) rule with selection intensity $\beta > 0$, giving a birth–death chain on $\{0, \dots, N\}$ with transitions $u_{i,i\pm1} = \frac{N-i}{N}\frac{i}{N}\big(1 + e^{\mp\beta(\delta + \theta)}\big)^{-1}$ and absorbing states $0, N$. Here $\rho_{D,C}$ and $\rho_{C,D}$ are absorption probabilities of the chain at $N$ from state $1$ and at $0$ from state $N-1$, that is, the fixation probabilities of a single cooperator and of a single defector. The absorbing chain alone does not determine a long-run frequency; in the limit of rare mutation, with a single mutant equally likely to arise in either monomorphic state (symmetric mutation), the population alternates between the two monomorphic states and the long-run frequency of cooperation is $\rho_{D,C}/(\rho_{D,C} + \rho_{C,D})$. Below, $\log$ is the natural logarithm.

**Proposition (cooperation threshold).** The ratio of fixation probabilities of a single cooperator and a single defector is
$$\frac{\rho_{D,C}}{\rho_{C,D}} = e^{\beta(N-1)(\delta + \theta)}.$$
Under the symmetric rare-mutation assumption, the long-run frequency of cooperation is at least $\omega \in (0,1)$ if and only if
$$\theta \ge \theta_0(\omega) = \frac{1}{(N-1)\beta}\log\frac{\omega}{1-\omega} - \delta .$$

## Depends on

None.

## Proof depends on

- [Moran Fixation](../../../../isothermal-theorem-for-evolutionary-graph-dynami/moran-fixation.md)

## Expansion

For a birth–death chain, $\rho_{D,C}/\rho_{C,D} = \prod_{k=1}^{N-1} u_{k,k+1}/u_{k,k-1}$, and by the transition probabilities above each factor is $(1 + e^{\beta(\delta+\theta)})/(1 + e^{-\beta(\delta+\theta)}) = e^{\beta(\delta+\theta)}$. Equivalently, the forward-to-backward ratio is the constant $e^{\beta(\delta+\theta)}$, so both fixation probabilities are [Moran fixation probabilities](../../../../isothermal-theorem-for-evolutionary-graph-dynami/moran-fixation.md) with fitness $e^{\pm\beta(\delta+\theta)}$; requiring $e^{\beta(N-1)(\delta+\theta)} \ge \omega/(1-\omega)$ gives $\theta_0$.

## Sources

- M. H. Duong, C. M. Durbac and T. A. Han, "Cost optimisation of hybrid institutional incentives for promoting cooperation in finite populations", Journal of Mathematical Biology 87 (2023), Section 2 (Cooperation frequency), Equations (5) and (6), <https://doi.org/10.1007/s00285-023-02011-6> (PMC10603005).
