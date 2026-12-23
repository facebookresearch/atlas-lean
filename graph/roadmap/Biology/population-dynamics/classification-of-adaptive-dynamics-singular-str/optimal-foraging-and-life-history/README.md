# Optimal foraging and life history

Charnov's marginal value theorem, on the time at which a forager should leave a patch, is in the folder [Marginal Value](../../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/marginal-value/README.md).

- [Smith–Fretwell optimal offspring size](smith-fretwell-optimal-offspring-size-f-s-f-s-s.md)
- [Cohen's bet-hedging germination fraction](cohens-bet-hedging-germination-dormancy-favored-iff-s-e-1-y-1.md)
- [Directional derivative of seed-bank growth](directional-derivative-of-seed-bank-growth.md)
- [Optimality of endpoint germination fractions](optimality-of-endpoint-germination-fractions.md)
- [First-order condition for an interior germination fraction](interior-germination-first-order-condition.md)

## Ideal free distribution

For a single species of total density $M>0$, let $p_i$ be the share of the population
in patch $i$ among $H\ge 1$ patches. Its payoff $V_i(Mp_i)$ is a strictly decreasing
function of local density $Mp_i\ge 0$. In the
[ideal free distribution](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/ideal-free-distribution/is-ifd.md)
(IFD), every occupied patch pays the same amount $V^*$, and no empty patch pays more.
In the carrying-capacity model each $V_i$ has a zero $K_i$,
and the empty-patch payoffs $r_i=V_i(0)$ are ordered $r_1>\cdots>r_H$.
The following two results assume continuity of each $V_i$, allow ties among the $r_i$
and do not require a zero.

- [Existence and uniqueness of the ideal free distribution](existence-and-uniqueness-of-the-ideal-free-distribution.md)
- [Convergence of pairwise migration to the ideal free distribution](convergence-of-pairwise-migration-to-the-ideal-free-distribution.md)

For an IFD occupying the first $k$ patches, the [evolutionary stability inequality](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/ideal-free-distribution/ifd-is-ess.md)
favours the IFD strictly over any different distribution when both are evaluated
at that other distribution's payoffs. It covers both $k=H$ and $k<H$, including
$V^*=r_{k+1}$ in the latter case.
