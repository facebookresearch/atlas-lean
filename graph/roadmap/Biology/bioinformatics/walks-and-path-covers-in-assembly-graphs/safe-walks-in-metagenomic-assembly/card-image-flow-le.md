# A decomposition into `k` paths leaves at most `2 ^ k` flow values

Let `tail head : E → V`
be an arc network on a finite arc type with decidable equality, `ord : V → ℕ` a vertex numbering
with `ord (tail e) < ord (head e)` for every arc `e`, and `(p, w)` a flow decomposition of the
flow `f : E → ℕ` into `k` walks from `s` to `t`. Then `f` takes at most `2 ^ k` distinct values.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), proof of Lemma 5 (with more than `2 ^ k` flow values there is no flow decomposition of size `k`).
