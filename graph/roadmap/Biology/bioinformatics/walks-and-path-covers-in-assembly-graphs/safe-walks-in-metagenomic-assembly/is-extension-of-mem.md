# Path incidence on consecutive top-cuts is an extension

Let `tail head : E → V` be an arc
network on a finite arc type, `ord : V → ℕ` a vertex numbering with `ord (tail e) < ord (head e)`
for every arc `e`, and `p : Fin k → List E` a family of walks from `s` to `t`, with `ord s < i` and
`i + 1 ≤ ord t`. If `g j` is an entry of `p j` lying in `topCut tail head ord i` and `g' j` is an
entry of `p j` lying in `topCut tail head ord (i + 1)`, for every `j`, then `g'` extends `g` at
number `i`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), proof of Lemma 3, reverse direction (the routing out of `Sᵢ` is an extension of the routing out of `S_{i-1}`).
