# Realization of the circular genome from scaffold strands

For strands
`σ : Fin (n + 3) → Bool` (`true` for the original orientation), `circularRealization n σ` orients
the point `(i, i + 1)` as `(σ i, σ (i + 1))` for `i ≤ n + 1` and the closing point `(0, n + 2)`
as `(!σ 0, !σ (n + 2))`: every scaffold has the strand `σ` in the cyclic reading order
`0, 1, …, n + 2, 0`.

## Sources

- S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Lemma 7 and its proof.
