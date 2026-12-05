# Daughter outcome probabilities

For mutation probabilities `p : V → V → ℝ` (the kernel
`μ^{(n)}` at one value of `n`), a daughter of a trait-`v` cell mutates to `u` (outcome
`some u`) with probability `p v u` when `adj v u` and `0` otherwise, and keeps the trait `v`
(outcome `none`) with probability `1 - ∑_{u : adj v u} p v u`.

## Sources

- V. Brouard, "Genetic composition of supercritical branching populations under power law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1.
