# Barbour's limit theorem for the duration of the closed stochastic epidemic

For the general stochastic epidemic in a closed population of size $N$ with $R_0>1$, the duration of a major outbreak exceeds $(1/r_1+1/r_2)\log N$ by a random amount converging in distribution, where $r_1$ and $r_2$ are the initial growth and final decay rates.

Let the Markov SIR epidemic in a closed population of size $N$ have infection rate $\beta SI/N$ and recovery rate $\gamma I$ with $\beta>\gamma>0$, started with one infective and $N-1$ susceptibles, and let $\sigma\in(0,1)$ be the final susceptible fraction, the root in $(0,1)$ of $\sigma=e^{-R_0(1-\sigma)}$ with $R_0=\beta/\gamma$. Let $T_N$ be the duration of the epidemic and set $r_1=\beta-\gamma$ and $r_2=\gamma-\beta\sigma>0$.

**Theorem (Barbour, 1975).** Under the hypotheses above, conditionally on a major outbreak,

$$
T_N-\Bigl(\frac{1}{r_1}+\frac{1}{r_2}\Bigr)\log N\xrightarrow{\ d\ }W ,
$$

where $W$ is a sum of independent contributions from the initial branching phase (involving the logarithm of the branching martingale limit) and the final linear death phase (an extreme-value-type law), plus a deterministic constant from the middle phase.

## Depends on

None.

## Proof depends on

- [Minor-outbreak probability of the general epidemic from its branching approximation](../../reproduction-numbers/household-reproduction-number-and-threshold/stochastic-epidemic-thresholds/ball-donnelly-strong-approximation-of-early-epidemics-by-branching-pro.md)
- [Kurtz's law of large numbers for the stochastic SIR epidemic](../../stochastic-epidemic-models/stochastic-sir-epidemic-and-its-law-of-large-num/tendsto-measure-deviation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Markov SIR epidemic and its three phases: branching growth, deterministic middle, linear decay.
2. Branching approximation with growth rate $r_1$ and martingale limit; linear death approximation with rate $r_2$.
3. Coupling of the phases and the limit law of the centred duration.

## Sources

- [A. D. Barbour, *The duration of the closed stochastic epidemic*, Biometrika 62 (1975), 477-482](https://doi.org/10.1093/biomet/62.2.477)
