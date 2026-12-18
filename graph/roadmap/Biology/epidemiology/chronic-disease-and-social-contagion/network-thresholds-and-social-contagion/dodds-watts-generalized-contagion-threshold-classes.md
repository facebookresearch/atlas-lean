# Dodds–Watts generalized model of social and biological contagion

In a dose-response contagion model with memory, the mean-field dynamics fall into universal classes determined by $P_1$ and $P_2$, the infection probabilities after one and two exposures: epidemic-threshold behaviour when $P_1>P_2/2$ and critical-mass behaviour when $P_1<P_2/2$.

Let individuals in a well-mixed population contact $r\ge 1$ random others per step; each contact with an infected individual transmits a dose with probability $p\in(0,1]$, doses are summed over the last $T\ge 1$ steps, and an individual becomes infected when the accumulated dose exceeds a random threshold, so that $P_k$ is the probability of infection after $k$ successful exposures. Infected individuals recover with probability $\rho\in(0,1]$ per step. Let $\phi^*(p)$ be the stable fixed-point fraction infected in the mean-field limit.

**Theorem (Dodds and Watts, 2005).** Under the hypotheses above, near the disease-free fixed point $\phi^*=0$, the transition in $p$ is continuous (an epidemic threshold at $p_c=\rho/(rTP_1)$) if

$$
P_1>\frac{P_2}{2},
$$

whereas if $P_1<P_2/2$ the transition is discontinuous with a critical mass, which either vanishes at a critical point (vanishing critical mass) or persists for all parameters (pure critical mass) according to the dose-threshold distribution; in the bistable regimes the infected fraction shows hysteresis.

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Dose-response contagion model with memory and its mean-field fixed-point equation.
2. Expansion of the fixed-point map near zero and the role of $P_1$ and $P_2$.
3. Classification into epidemic-threshold, vanishing-critical-mass and pure-critical-mass classes.

## Sources

- [P. S. Dodds and D. J. Watts, *A generalized model of social and biological contagion*, Journal of Theoretical Biology 232 (2005), 587-604](https://doi.org/10.1016/j.jtbi.2004.09.006)
