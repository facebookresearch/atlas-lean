# At most `k ^ k` routings over a top-cut

Let `tail head : E → V` be an arc network on a
finite arc type and `ord : V → ℕ` a vertex numbering. For every `i` and `k`, there are at most
`k ^ k` routings `g : Fin k → E` of `k` paths out of `{v | ord v < i}`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), proof of Lemma 4 (a routing is a surjection from `[k]` onto a top-cut of at most `k` arcs).
