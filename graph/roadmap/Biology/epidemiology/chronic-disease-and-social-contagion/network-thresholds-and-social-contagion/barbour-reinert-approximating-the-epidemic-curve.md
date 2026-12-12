# Barbour–Reinert approximation of the epidemic curve

In a large Markov SIR epidemic started by few infectives, the susceptible fraction over the whole course of a major outbreak is uniformly close to the deterministic SIR curve shifted by a random time determined by the early branching phase.

Let a closed population of size $N$ undergo the Markov SIR epidemic with infection rate $\beta S I/N$ and recovery rate $\gamma I$, $\beta>\gamma>0$, started at time $0$ with a fixed number $m\ge 1$ of infectives, and couple it with the linear birth–death process with birth rate $\beta$ and death rate $\gamma$ started from $m$ individuals, whose growth rate is $r=\beta-\gamma$ and whose martingale limit $W=\lim_te^{-rt}Y(t)$ is positive exactly on survival. Let $s$ be the solution of the deterministic SIR equations for the susceptible fraction with $1-s(t)\sim\frac{\beta}{r}e^{rt}$ as $t\to-\infty$, matching the cumulative births $\int_0^t\beta Y\approx\frac{\beta}{r}We^{rt}$ of the coupled process, and set $S_N(t)=N-m$ for $t<0$.

**Theorem (Barbour and Reinert, 2013).** Under the hypotheses above, on the event that the coupled birth–death process survives,

$$
\sup_{t\in\mathbb{R}}\left|\frac{S_N(t)}{N}-s\Bigl(t-\frac{\log N-\log W}{r}\Bigr)\right|\longrightarrow 0\quad\text{in probability as }N\to\infty ,
$$

The source proves this for general infectivity profiles under moment conditions, with explicit bounds on the probability of deviations; the Markov case stated here is the special case of exponential infectious periods.

## Depends on

None.

## Proof depends on

- [Minor-outbreak probability of the general epidemic from its branching approximation](../../reproduction-numbers/household-reproduction-number-and-threshold/stochastic-epidemic-thresholds/ball-donnelly-strong-approximation-of-early-epidemics-by-branching-pro.md)
- [Kurtz's law of large numbers for the stochastic SIR epidemic](../../stochastic-epidemic-models/stochastic-sir-epidemic-and-its-law-of-large-num/tendsto-measure-deviation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. General SIR model with i.i.d. infectivity profiles and its branching approximation, Malthusian parameter and martingale limit.
2. Deterministic integral equation for the epidemic curve and the random time shift.
3. Coupling of the early, middle and late phases and the uniform error bound.

## Sources

- [A. D. Barbour and G. Reinert, *Approximating the epidemic curve*, Electronic Journal of Probability 18 (2013), no. 54, 1-30](https://doi.org/10.1214/EJP.v18-2557)
