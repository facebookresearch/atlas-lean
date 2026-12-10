# Extension cost of a chain

`∑ G_ℓ G′_ℓ` over consecutive anchors `(i_ℓ, j_ℓ)`,
`(i_{ℓ+1}, j_{ℓ+1})`, with gap lengths `G_ℓ = i_{ℓ+1} - (i_ℓ + k)` and `G′_ℓ = j_{ℓ+1} - (j_ℓ + k)`
(truncated at `0`): the number of cells quadratic-time dynamic programming fills between the
anchors.

## Sources

- J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n) time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7) (2023), Results, "Extension and chaining runtimes".
