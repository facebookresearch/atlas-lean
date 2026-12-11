# An optimal consistent reduction collapses one subtree

Let `X` be a taxonomy tree with
root `⊥` (the ancestors of every taxon form a chain), let `A : Fin N → X` be a consistent
annotation tuple (no entry is a strict ancestor of another) and let `1/2 < α ≤ 1`. Then there
are a taxon `x̂` and a consistent reduction `A''` of `A` such that (i) `A''` has an
`α`-majority; (ii) `|H(A) - H(A'')| ≤ |H(A) - H(B)|` for every consistent reduction `B` of `A`
with an `α`-majority; and (iii) `A''` differs from `A` only in entries that become `x̂`. Moreover
`A''` collapses exactly the entries of the subtree of `x̂` onto `x̂`,
`A'' k = if x̂ ≤ A k then x̂ else A k`, and `x̂` accounts for at least `α N` entries of `A''`.

## Sources

- after N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1, Proposition 1 and its proof, stated there for any n-tuple of annotations.
