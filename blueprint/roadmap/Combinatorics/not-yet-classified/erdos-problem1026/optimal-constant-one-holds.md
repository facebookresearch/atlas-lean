# Optimal Constant One holds

Resolved true: All five targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner
weighted Erdos-Szekeres theorem (k^2 distinct positive reals summing to 1 have a monotone
subsequence of sum >= 1/k). It gives 1 admissible for all n by padding to the next square with
tiny distinct trailing terms (1/ceil(sqrt n) >= (1-eps)/sqrt n eventually); lowerBoundSqrtTwo
follows by downward closure (also Hanani). upperBoundOne: at square n=k^2, k decreasing blocks
of k nearly equal increasing values have every monotone subsequence sum ~1/k, so no c>1 is
admissible. hananiPartition is Hanani's (sqrt2+o(1))sqrt n monotone partition bound. Encoding
matches upstream verbatim. This records external mathematics; no external Lean proof was
replayed or imported by this migration. This target holds: Target optimalConstantOne holds. All
five targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner weighted Erdos-Szekeres
theorem (k^2 distinct positive reals summing to 1 have a monotone subsequence of sum >= 1/k). It
gives 1 admissible for all n by padding to the next square with tiny distinct trailing terms
(1/ceil(sqrt n) >= (1-eps)/sqrt n eventually); lowerBoundSqrtTwo follows by downward closure
(also Hanani). upperBoundOne: at square n=k^2, k decreasing blocks of k nearly equal increasing
values have every monotone subsequence sum ~1/k, so no c>1 is admissible. hananiPartition is
Hanani's (sqrt2+o(1))sqrt n monotone partition bound. Encoding matches upstream verbatim.

## Sources

- Erdos Problems #1026, https://www.erdosproblems.com/1026; J. Tidor, V. Wang, B. Yang, 1-color-avoiding paths, special tournaments, and incidence geometry (2016), https://arxiv.org/abs/1608.04153; formal-conjectures erdos_1026 and variants, https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean. Moved from `OpenConjectures/Combinatorics/ErdosProblem1026`.
