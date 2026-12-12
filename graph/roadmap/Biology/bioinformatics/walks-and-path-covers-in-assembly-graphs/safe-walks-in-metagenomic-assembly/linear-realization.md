# Realization of the linear genome from scaffold strands

For strands `σ : ℕ → Bool`
(`true` for the original orientation), `linearRealization n σ` orients the point `(i, i + 1)` as
`(σ i, σ (i + 1))`: every scaffold has the strand `σ` in the reading order `0, 1, …, n`.

## Sources

- S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Lemma 6 and its proof.
