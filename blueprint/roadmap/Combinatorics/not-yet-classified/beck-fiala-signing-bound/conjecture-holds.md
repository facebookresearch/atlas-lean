# Conjecture holds

`conjecture` in full, as a statement: there is `C > 0` such that for all `t ≤ n` and `δ > 0`, once
`m` is large enough, at least a `1 - δ` fraction of the set systems on `m` elements and `n` sets in
which each element lies in exactly `t` sets have a signing whose sum on every set is at most
`C * √t` in absolute value.

Franks and Saks (2020, Theorem 1.9; arXiv v2) prove, for a random `t`-sparse matrix `M` with `m`
rows and `n` columns in their notation (each column chosen uniformly at random from the vectors with
`t` ones and `m - t` zeroes; their `m` rows are the declaration's `n` sets and their `n` columns its
`m` elements), that "If `n = Ω(m³ log² m)` then `disc(M) ≤ 2` with probability at least
`1 − O(√(m log n / n))`". The AIM problem list (Problem 1.2) is set in the same random model: it
reports Ezra and Lovett's bounds `O(√(t log t))` when there are at least as many sets as elements
and `O(1)` when the number of elements is at least the number of sets to the power `t`, and asks
about the remaining range. The preprint of Guo, Fang and Lu (arXiv:2609.11189, September 2026,
unrefereed) claims the bound `3√(2πt)` for every set system in which each element lies in at most
`t` sets.

Source: C. Franks and M. Saks, On the discrepancy of random matrices with many columns, Random
Structures Algorithms 57 (2020), no. 1, 64–96, https://doi.org/10.1002/rsa.20909, Theorem 1.9
(quoted from arXiv:1807.04318v2); AIM problem list, Hereditary discrepancy and factorization norms,
Problem 1.2, http://aimpl.org/hereddiscrep/1/; E. Ezra and S. Lovett, On the Beck-Fiala conjecture
for random set systems, APPROX/RANDOM 2016, LIPIcs 60, 29:1–29:10,
https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2016.29, Theorems 3 and 4; S. Guo, E. X. Fang and J.
Lu, Vector balancing via directional total variation, arXiv:2609.11189 (2026), abstract.
