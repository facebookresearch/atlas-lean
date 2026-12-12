# Superimposed scores

For a list `s₁`, a finite set `P` of words and a position `i`,
`superimposedScore s₁ P i` lays the vector `l_w` of every `w ∈ P` on every occurrence of `w` in
`s₁` and takes the largest score at position `i`: the maximum of `suffixScore w k i` over `w ∈ P`
and `k ∈ occurrences w s₁`. It is `0` when no such occurrence contains position `i`.

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, proof of Proposition 1 (superimposing `l_w` on all the occurrences of `w` in `s₁`, maximum score at each position).
