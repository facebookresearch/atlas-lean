# Hybrid incentives are cheaper than pure ones

This page compares the expected total cost an institution pays to sustain cooperation in a finite well-mixed population under pure reward, pure punishment, or a hybrid scheme that combines the two. It asks how the hybrid cost relates to the two pure costs and when a pure scheme is already optimal.

**Model.** A well-mixed population of $N \ge 2$ players, each a cooperator (C) or defector (D), plays a cooperation dilemma; with $j$ cooperators let $\Pi_C(j), \Pi_D(j)$ be the average payoffs and $\delta = \Pi_C(j) - \Pi_D(j)$. For the donation game (benefit $B >$ cost $c$) and the public goods game (group size $n$, multiplier $1 < r < n$, contribution $c$),

$$\delta_{\mathrm{DG}} = -\Big(c + \frac{B}{N-1}\Big), \qquad \delta_{\mathrm{PGG}} = -c\Big(1 - \frac{r(N-n)}{n(N-1)}\Big),$$

both negative and independent of $j$. An institution raises each cooperator's payoff by $\theta$ at cost $\theta/a$ (reward) or lowers each defector's payoff by $\theta$ at cost $\theta/b$ (punishment), with efficiency ratios $a, b > 0$; the **hybrid** scheme pays $\theta\min(j/a, (N-j)/b)$ per generation. Strategies update by the pairwise-comparison (Fermi) rule with selection intensity $\beta > 0$, giving a birth–death chain on $\{0, \dots, N\}$ with transitions $u_{i,i\pm1} = \frac{N-i}{N}\frac{i}{N}\big(1 + e^{\mp\beta(\delta + \theta)}\big)^{-1}$ and absorbing states $0, N$. Let $U = (u_{ik})_{i,k=1}^{N-1}$ be the matrix of transition probabilities among the transient states $1, \dots, N-1$, with $u_{i,i} = 1 - u_{i,i+1} - u_{i,i-1}$ and all other entries zero, and $I$ the identity matrix. With fundamental matrix $(n_{ik}) = (I-U)^{-1}$ on the transient states, whose entry $n_{ik}$ is the expected number of visits to state $k$ starting from state $i$, and a mutant equally likely to arise in either monomorphic state, the expected total costs are

$$E_{\mathrm{mix}}(\theta) = \frac{\theta}{2}\sum_{j=1}^{N-1}(n_{1j} + n_{N-1,j})\min\Big(\frac{j}{a}, \frac{N-j}{b}\Big),$$

and $E_r$, $E_p$ with $j/a$, respectively $(N-j)/b$, in place of the minimum.

**Proposition (hybrid incentives are cheaper).** For all $\theta$, $E_{\mathrm{mix}}(\theta) \le \min\{E_r(\theta), E_p(\theta)\}$. If $b/a \le 1/(N-1)$ then $E_{\mathrm{mix}} = E_r$ (pure reward is optimal), and if $b/a \ge N-1$ then $E_{\mathrm{mix}} = E_p$ (pure punishment is optimal); if $1/(N-1) < b/a < N-1$, then $E_{\mathrm{mix}}(\theta) < \min\{E_r(\theta), E_p(\theta)\}$ for every $\theta > 0$. At $\theta = 0$ all three costs vanish, so there are no strict savings there.

## Depends on

None.

## Proof depends on

None.

## Expansion

The cost comparison is termwise: $\min(j/a, (N-j)/b)$ is at most each argument, and every entry $n_{1j}, n_{N-1,j}$ is positive because every transient state is reachable from every other. In the intermediate range $j/a > (N-j)/b$ at $j = N-1$ and $j/a < (N-j)/b$ at $j = 1$, so for $\theta > 0$ both inequalities are strict. The minimum equals $j/a$ for every $j \le N-1$ iff it does at $j = N-1$, i.e. $(N-1)/a \le 1/b$, and symmetrically for punishment. The hybrid scheme requires the institution to observe the current number of cooperators.

## Sources

- M. H. Duong, C. M. Durbac and T. A. Han, "Cost optimisation of hybrid institutional incentives for promoting cooperation in finite populations", Journal of Mathematical Biology 87 (2023), Proposition 1 (proof in Section 6.2), <https://doi.org/10.1007/s00285-023-02011-6> (PMC10603005).
