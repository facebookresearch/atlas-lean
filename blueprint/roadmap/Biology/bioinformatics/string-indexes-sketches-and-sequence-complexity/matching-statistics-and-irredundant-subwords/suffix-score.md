# Score of a suffix

For a list `w` and positions `k` and `i`, `suffixScore w k i` is the
score that the vector `l_w` places on position `i` when it is laid on an occurrence of `w` at
position `k`. When `k ≤ i < k + |w|`, position `i` holds the `j`-th letter of the occurrence, for
`j = i - k + 1`, and the score is `l_w[j] = |w| - j + 1 = |w| - (i - k)`, the length of the suffix
of `w` that starts there; at the other positions the score is `0`.

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, proof of Proposition 1 (the vector `l_w[j] = |w| - j + 1`, `j = 1, …, |w|`).
