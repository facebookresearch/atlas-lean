# Every walk crosses each top-cut exactly once

Let `tail head : E → V` be an arc network and
`ord : V → ℕ` a vertex numbering with `ord (tail e) < ord (head e)` for every arc `e`. If `l` is a
walk from `o` to `d` and `ord o < i ≤ ord d`, then exactly one entry `e` of `l` satisfies
`ord (tail e) < i ≤ ord (head e)`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), proof of Lemma 3 (the incidence of the paths on a top-cut is a routing).
