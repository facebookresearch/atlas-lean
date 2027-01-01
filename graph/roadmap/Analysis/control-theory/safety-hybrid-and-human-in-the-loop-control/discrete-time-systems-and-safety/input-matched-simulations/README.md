# Composing input-matched simulations

For three discrete-time systems with common inputs, single-valued updates and states in one metric space, two successive input-matched approximate simulation relations compose with error at most the sum of their tolerances.

## Idea

A pair in the composite has a witness in the middle system. The distance estimate uses that witness, and the next step uses its successor under the same input.

## Statements

- [Composition of approximate simulations](composition-with-additive-error.md)
- [Input-matched approximate simulation](input-matched-approximate-simulation.md)

## Sources

- A. Girard and G. J. Pappas, [*Approximation Metrics for Discrete and Continuous Systems*](https://repository.upenn.edu/bitstreams/bdaf3ae5-c267-4aa1-93d6-9e911a9eb570/download), *IEEE Transactions on Automatic Control* 52(5) (2007), 782–798, Definition 10 and Proposition 2(3), p. 786.
