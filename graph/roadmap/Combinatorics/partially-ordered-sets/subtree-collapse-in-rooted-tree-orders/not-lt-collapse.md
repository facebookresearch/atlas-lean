# Collapsing keeps an antichain family an antichain

Let `A : ι → X` be a family in which
no node is a strict ancestor of another (`∀ i j, ¬ A i < A j`), and let `x` be a node such that
no `A j` is a strict ancestor of `x`. Then no node of the family `i ↦ collapse x (A i)` is a
strict ancestor of another.

## Sources

- N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (consistency of reductions and the proof of Proposition 1).
