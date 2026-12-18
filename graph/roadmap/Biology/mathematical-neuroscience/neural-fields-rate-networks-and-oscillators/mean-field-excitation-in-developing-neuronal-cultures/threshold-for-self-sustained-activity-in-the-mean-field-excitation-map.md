# Threshold for self-sustained activity in the mean-field excitation map

Consider a connected network of neurons in which each neuron has on average $z > 0$ neighbours, and a neuron fires at the next time step with probability $p \in (0,1)$ in response to each excited neighbour, independently. If $q_t \in [0,1]$ is the fraction of excited neurons at time $t$, the mean-field dynamics is

$$q_{t+1} = 1 - (1-p)^{z q_t}.$$

**Proposition.** The interval $[0,1]$ is forward invariant, every forward orbit $(q_t)$ is monotone in $t$, and the only attractors are fixed points. Moreover:

1. if $-z\log(1-p) \le 1$, the only fixed point is $q_1^* = 0$, and it attracts every orbit;
2. if $-z\log(1-p) > 1$, there are exactly two fixed points: $q_1^* = 0$ is a repeller and $q_2^* \in (0,1)$ is a stable attractor.

Hence the transition to self-sustained activity occurs at the critical connectivity

$$\bar z_1 = \frac{-1}{\log(1-p)}, \qquad p = \frac{1}{\bar z_1} + O\!\left(\frac{1}{\bar z_1^2}\right),$$

and the nonzero steady level $q_2^*$ satisfies $(1 - q_2^*)^{1/q_2^*} = (1-p)^z$, increasing with $z$.

## Remarks

See also these pages on the map, written there as $q \mapsto 1 - e^{-Cq}$ with $C = -z\log(1-p)$:

- [invariance of the interval](../mean-field-excitation-thresholds/iterate-mem.md), [monotone orbits](../mean-field-excitation-thresholds/monotone-or-antitone.md) and [convergence to a fixed point](../mean-field-excitation-thresholds/exists-fixed-limit.md), which state, for $C > 0$, that $[0,1]$ is forward invariant, that each orbit is nondecreasing or nonincreasing according to its first step, and that each orbit from $[0,1]$ converges to a fixed point in $[0,1]$;
- [the silent regime](../mean-field-excitation-thresholds/silent-regime.md), which states item 1: for $0 < C \le 1$, zero is the only nonnegative fixed point and attracts every orbit;
- [the active regime](../mean-field-excitation-thresholds/active-regime.md), which states for $C > 1$ that there is exactly one positive fixed point, that it lies in $(0,1)$, and that every orbit from $(0,1]$ converges to it; [escape from silence](../mean-field-excitation-thresholds/escape-from-silence.md), which states that zero then repels, every positive start eventually exceeding one positive distance from it; and [local geometric attraction](../mean-field-excitation-thresholds/local-geometric-attraction.md), which states that a positive fixed point attracts nearby states at a geometric rate;
- [the critical connectivity](../mean-field-excitation-thresholds/critical-connectivity.md) and [the connectivity threshold](../mean-field-excitation-thresholds/connectivity-threshold.md), which define $\bar z_1 = -1/\log(1-p)$ for $0 < p < 1$ and state that $\bar z_1 > 0$, that $-z\log(1-p)$ equals $1$ at $z = \bar z_1$, and that it exceeds $1$ exactly when $z > \bar z_1$; and [the probability at the threshold](../mean-field-excitation-thresholds/probability-at-threshold.md), which states that $p = 1 - e^{-1/\bar z_1}$ and that $1/\bar z_1$ approximates it within $1/(2\bar z_1^2)$;
- [the steady level](../mean-field-excitation-thresholds/fixed-power-identity.md) and [its growth with the connectivity](../mean-field-excitation-thresholds/fixed-lt-of-connectivity-lt.md), which state that a positive fixed point $r$ satisfies $(1 - r)^{1/r} = (1-p)^z$, and that the positive fixed point increases strictly with $z$ where it exists.

## Expansion

The map $f(q) = 1 - e^{zq\log(1-p)}$ is increasing and strictly concave on $[0,1]$, with $f(0) = 0$, $f(1) < 1$ and $f'(0) = -z\log(1-p)$. An increasing one-dimensional map has monotone orbits converging to fixed points. Concavity allows at most one positive fixed point, which exists exactly when the slope at the origin exceeds $1$, in which case the origin is repelling and the positive fixed point attracting. This mirrors the percolation picture of the geometric model, in which a spanning cluster of connected cells appears once the mean number of neighbours exceeds a critical value.

## Sources

- I. Y. Tyukin, D. Iudin, F. Iudin, T. Tyukina, V. Kazantsev, I. Mukhina and A. N. Gorban, "Simple model of complex dynamics of activity patterns in developing networks of neuronal cultures", *PLOS ONE* 14 (2019), e0218304, section "Mean-field dynamic model of neuronal excitation", Eqs. (2)–(3) and Proposition 1, proved in the Appendix. <https://doi.org/10.1371/journal.pone.0218304> (PMC6597067)
