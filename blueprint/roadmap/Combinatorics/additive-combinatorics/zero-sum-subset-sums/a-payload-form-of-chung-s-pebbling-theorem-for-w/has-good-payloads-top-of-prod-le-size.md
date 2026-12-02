# Payload form of Chung's theorem for directed weighted cubes

Let `k₁ ≤ k₂ ≤ ⋯ ≤ kₙ` be
integers with every `kᵢ ≥ 2`, and let `Good` be admissible on the directed cube with these
weights: any `kᵢ` payloads good at a vertex `v` with `vᵢ = false` have a payload good at the
vertex where `vᵢ` is set to `true` that is at most their sum. Then for every configuration of at
least `k₁ k₂ ⋯ kₙ` pebbles whose payloads are good at their vertices, some payload good at the top
vertex `(true, …, true)` is at most the total payload of the configuration.

This is not the operational statement that pebbling moves reach the top vertex, which is not
formalised here. The order `k₁ ≤ ⋯ ≤ kₙ` is an assumption of this version, taken from Bergwerf's
Theorem 5.15; Chung's Theorem 3 has no such assumption.

## Sources

- F. R. K. Chung, *Pebbling in hypercubes*, SIAM J. Discrete Math. 2 (1989), 467–472, Theorems 3 and 6 (Theorem 3 is stated there with a sketch of proof); the proof follows H. Bergwerf, *An Exploration of Graph Pebbling*, MSc thesis, Radboud University (2023), arXiv:2303.04590, Theorem 5.15.
