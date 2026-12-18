# Capocelli-Ricciardi diffusion limit of Stein's neuron model

Stein's neuron model, with exponential decay of the potential between Poisson excitatory and inhibitory jumps, converges to the Ornstein-Uhlenbeck diffusion when jumps shrink and rates grow with fixed drift and variance, and first-passage times converge accordingly.

Let $V$ decay as $\dot V = -V/\tau$ between jumps of size $+a_E$ and $-a_I$ arriving as independent Poisson processes of rates $\lambda_E, \lambda_I$, with $\tau > 0$. Consider a sequence of such models with $a_E, a_I \to 0$ and $\lambda_E, \lambda_I \to \infty$ such that $\mu = \lambda_E a_E - \lambda_I a_I$ and $\sigma^2 = \lambda_E a_E^2 + \lambda_I a_I^2$ stay fixed, and let $T_S$ be the first passage time through a fixed threshold $S > V(0)$.

**Theorem (Capocelli and Ricciardi, 1971).** Under the hypotheses above, the processes $V$ converge in distribution, on every finite time interval, to the Ornstein-Uhlenbeck diffusion

$$
dV_t = \Big(-\frac{V_t}{\tau} + \mu\Big) dt + \sigma\, dW_t ,
$$

and the first-passage times $T_S$ converge in distribution to the first-passage time of this diffusion through $S$.

## Depends on

None.

## Proof depends on

- [Exponential interarrivals give a Poisson process](../../../../Probability/point-processes/poisson-processes/is-poisson-process-count.md)
- [Stationary Ornstein–Uhlenbeck process](../../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/is-stationary-ornstein-uhlenbeck.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stein's jump model and its generator.
2. Kramers-Moyal truncation and weak convergence to the Ornstein-Uhlenbeck diffusion.
3. Convergence of first-passage times through a fixed threshold.

## Sources

- [R. M. Capocelli and L. M. Ricciardi, *Diffusion approximation and first passage time problem for a model neuron*, Kybernetik 8 (1971), 214-223](https://doi.org/10.1007/BF00288750)
