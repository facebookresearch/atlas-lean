# Kurtz and Rodrigues's Poisson representations of branching Markov and measure-valued branching processes

Branching Markov processes and superprocesses are projections of particle systems whose levels form, at each time, a Poisson random measure given the population.

Let $E$ be a locally compact separable metric space and consider a branching Markov process on $E$, or a measure-valued branching process (superprocess) with spatial motion and branching mechanism. Represent the population by particles $(x_i, u_i)$ with locations $x_i \in E$ and levels $u_i \in [0,\infty)$ evolving under level-dependent birth and death dynamics designed for the model.

**Theorem (Kurtz and Rodrigues, 2011).** If at time $0$ the levels form, conditionally on the population measure $X_0$, a Poisson random measure on $E \times [0,\infty)$ with mean measure $X_0 \otimes \text{Lebesgue}$, then for every $t \ge 0$ this property persists, that is

$$
\sum_i \delta_{(x_i(t), u_i(t))} \,\Big|\, X_t \ \sim\ \mathrm{PRM}\bigl(X_t(dx)\,du\bigr),
$$

and the projected process $X_t$ is the given branching Markov process or superprocess. This gives a lookdown-type construction of superprocesses that carries genealogical information and yields direct proofs of the branching property and of convergence results.

## Depends on

- [Poisson random measure with σ-finite intensity](../../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Branching Mechanism](../../../../Probability/branching-processes/superprocesses/branching-mechanism.md)

## Proof depends on

- [The lookdown construction: almost-sure path convergence to the Fleming–Viot process](../../../population-genetics/diffusion-theory/fleming-viot-processes/fleming-viot-duality-and-lookdown/lookdown-construction.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Particle systems with locations and levels and their level-dependent dynamics.
2. Conditional Poisson structure of levels given the population and the Markov mapping argument.
3. Identification of the projected processes as branching Markov processes and superprocesses, with genealogical consequences.

## Sources

- [Kurtz and Rodrigues, *Poisson representations of branching Markov and measure-valued branching processes*, The Annals of Probability (2011)](https://doi.org/10.1214/10-AOP574)
