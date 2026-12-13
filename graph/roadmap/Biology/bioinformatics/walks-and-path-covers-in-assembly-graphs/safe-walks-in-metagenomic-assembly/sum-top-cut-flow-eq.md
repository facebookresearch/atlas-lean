# The flow across each top-cut is the total weight

Let `tail head : E → V` be an arc network
on a finite arc type with decidable equality, `ord : V → ℕ` a vertex numbering with
`ord (tail e) < ord (head e)` for every arc `e`, and `(p, w)` a flow decomposition of the flow
`f : E → ℕ` into `k` walks from `s` to `t`. If `ord s < i ≤ ord t`, then the flows on the arcs of
`topCut tail head ord i` add up to `∑ j, w j`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 2, "Notation" (the total flow `F`), and Section 3 (the row `∑ᵢ wᵢ = F` of every linear system).
