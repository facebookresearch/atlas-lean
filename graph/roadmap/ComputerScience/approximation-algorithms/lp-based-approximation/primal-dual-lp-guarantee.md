# Primal–dual frequency guarantee for weighted set cover

For `n ≥ 1`, a
covering indexed family and nonnegative weights, the fractional program agrees with the
set-cover model, its Lagrange primal value is the fractional optimum, and at every dual-feasible
multiplier its Lagrange dual function is the sum of the prices. Every run starts with the empty
selection and zero dual vector, chooses any uncovered element and any containing
minimum-slack set, raises that coordinate by the slack, and selects the set.
Ties and zero-slack steps are allowed. All reachable dual vectors are feasible,
selected sets stay tight, and unfinished runs can continue. Every run takes at
most `n` steps; a completed run exists and every completed run costs at most the
frequency times the dual objective, the fractional optimum, and the integral
optimum. No LP solver is part of the run relation.

The Lagrange-value identities let
`Problem.dualValue_le_relaxationValue_of_lagrange` apply the prerequisite weak
duality theorem to the middle bound. Distinct indices may name identical sets.

## Sources

- Williamson and Shmoys, *The Design of Approximation Algorithms* (2011), §§1.4–1.5 and §7.1, Algorithm 7.1 and Theorem 7.1; Bar-Yehuda and Even, “A linear-time approximation algorithm for the weighted vertex cover problem”, *Journal of Algorithms* 2 (1981), 198–203.
