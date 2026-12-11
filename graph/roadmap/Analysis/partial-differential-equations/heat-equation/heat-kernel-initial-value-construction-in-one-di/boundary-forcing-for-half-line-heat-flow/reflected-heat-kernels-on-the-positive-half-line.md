# Reflected heat kernels on the positive half-line

For $k>0$ and $s>0$ set $H(z,s)=(4\pi ks)^{-1/2}\exp(-z^2/(4ks))$. For $x,y\ge0$ the reflected kernels are

$$G_D(x,y,s)=H(x-y,s)-H(x+y,s),\qquad G_N(x,y,s)=H(x-y,s)+H(x+y,s).$$

The sign distinguishes odd continuation of the initial datum for zero Dirichlet values from even continuation for zero Neumann derivative. The variable $y$ is the initial or source position; $x$ is the observation position.

## Depends on

- [Heat data at the left end of a half-line](heat-data-at-the-left-end-of-a-half-line.md)
- [Fundamental solution of the heat equation](../../heat-kernel.md)

## Related topics

- [Brownian transition density killed at a barrier](../../../../../Probability/stochastic-calculus/strong-markov-property-and-reflection-principle/brownian-bridge-barriers/brownian-density-killed-at-a-barrier.md): taking the barrier at zero, reflecting both spatial coordinates and using Brownian time $2ks$ gives the same Dirichlet kernel in the interior. It does not give the Neumann sum or the forced boundary terms.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=117), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.1)–(3.2.5) and the continuation convention preceding (3.2.4), pp. 106–107.
