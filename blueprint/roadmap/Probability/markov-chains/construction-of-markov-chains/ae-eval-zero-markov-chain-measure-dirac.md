# The canonical Markov chain started at a point is there at time zero

Let `S` be a
measurable space with measurable singletons, `κ` a Markov kernel from `S` to `S` and `x ∈ S`.
Under the canonical Markov chain measure `markovChainMeasure κ (Measure.dirac x)` on the path
space `S^ℕ`, the initial coordinate `ω₀` equals `x` almost surely.

## Sources

- original to this formalization, read off the initial distribution (`markovChainMeasure_initial_distribution`) with Mathlib's `HasLaw.ae_eq_of_dirac`; it extends the finite-state `FiniteMarkovChain.ae_eval_zero_markovChainMeasure` to every Markov kernel.
