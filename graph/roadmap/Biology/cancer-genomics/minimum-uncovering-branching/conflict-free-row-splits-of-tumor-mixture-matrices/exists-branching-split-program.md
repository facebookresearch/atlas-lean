# From a branching to its split

One arithmetic program does the following for every
binary `m × n` matrix `M` with `k` distinct column supports and every branching `B` of its
containment digraph, given the input encoding of `EncodesOriginal` and `B` encoded from cell
`66 + m n` as in `EncodesBranching`. It halts within `1100 (1 + k m n)` executed instructions,
the final `halt` included, with a matrix `M'` with `m'` rows and a map `p` from its rows to the
rows of `M` encoded from cell `0` as in `EncodesSplit`, where `M'` is a conflict-free row split of
`M` along `p`, `m'` is the number `|U(B)|` of `B`-uncovered pairs and `M'` has `|I(B)|` distinct
rows, the number of `B`-irreducible vertices.

## Sources

- Hujdurović, Husić, Milanič, Rizzi and Tomescu, "Perfect phylogenies via branchings in acyclic digraphs and a generalization of Dilworth's theorem", ACM Transactions on Algorithms 14 (2018), https://doi.org/10.1145/3182178; arXiv:1701.05492, Theorem 2.1 and Definition 2.2. The program, its machine model and the constant `1100` are derived here.
