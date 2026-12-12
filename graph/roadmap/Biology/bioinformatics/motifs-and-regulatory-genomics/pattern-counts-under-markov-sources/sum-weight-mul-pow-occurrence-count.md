# Transfer-matrix identity for pattern counts

Let `M` be a deterministic automaton over a
finite alphabet `A`, with finitely many states, recognizing `A* W` and non `m`-ambiguous, let
`ρ(c, b)` be weights in a commutative semiring `R`, indexed by a word `c` of length `m` and a letter
`b`, and let `wt` be a weight on words with `wt(x b) = wt(x) ρ(c, b)` whenever `m ≤ |x| < ℓ`, where
`c` is the word of the last `m` letters of `x`. Then, for `ℓ ≥ m`,
`∑_{|x| = ℓ} wt(x) y^{N(x)} = u (P + y Q)^{ℓ - m} 𝟏`, where `N(x) = occurrenceCount W m x`, `u(q)`
is the total weight of the words of length `m` that reach the state `q`, and `P`, `Q` are the
non-counting and counting parts of the transition matrix of `ρ` on the states reached on words of
length at least `m`. For a finite set of words `W`, `occurrenceCount_eq_countFrom` identifies `N`
with the count of `sum_weight_mul_pow_countFrom` in
`CSLibExt.Bioinformatics.Motifs.PatternCount.Automaton`.

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 2.3, Theorem 5 and Corollary 6.
