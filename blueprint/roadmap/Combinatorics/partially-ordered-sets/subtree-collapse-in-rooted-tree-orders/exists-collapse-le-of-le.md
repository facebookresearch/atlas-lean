# An optimal antichain reduction collapses a single subtree

Let `X` be a rooted tree with
root `⊥` (the ancestors of every node form a chain), let `A : ι → X` be a family over a finite
index type in which no node is a strict ancestor of another, let `t` be a real threshold with
`0 < t ≤ |ι|`, and let `Φ` be an objective with values in a linear order such that `Φ B ≤ Φ C`
whenever `B i = B j` implies `C i = C j` for all `i` and `j`. Then there is a node `x` such that the
family `A'' = (i ↦ collapse x (A i))` satisfies `A'' ≤ A`, has no node that is a strict ancestor of
another, takes the value `x` at least `t` times, and has `Φ A'' ≤ Φ B` for every family `B ≤ A` in
which no node is a strict ancestor of another and some node occurs at least `t` times.

## Sources

- N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1, Proposition 1 and its proof.
