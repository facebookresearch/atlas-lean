# Allelopathic phytoplankton model with fear: permanence

For all real `a`, `b`, `c`, `k`,
`m`, `IsPermanent a b c k m` says that there are constants `m₀, M₀ > 0` such that every forward
solution with `x(0), y(0) > 0` satisfies, for every `ε > 0`, eventually
`m₀ - ε ≤ x(t), y(t) ≤ M₀ + ε`.

The source's Definition 2.1, for its system (6) with positive parameters, asks for
`m₀ ≤ lim inf ≤ lim sup ≤ M₀` for both coordinates of every solution with `x(0), y(0) > 0`, with
`m₀, M₀ > 0` independent of the solution.

## Sources

- S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1, Definition 2.1.
