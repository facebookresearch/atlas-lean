# Dynamic program for the last-one-out model

For the loss rate `μ`, the computation in
`TimeM ℕ` that runs from the leaves to the root of `T` and returns the tree of the shape of `T`
with a pair of reals on the stem of every subtree, computing `s = e^{-μℓ}` once for each edge of
length `ℓ`: a leaf edge gets `(s, 1 - s)`, at a cost of `4`; at `node ℓ k sub` it first runs on
each subtree `sub i`, at the sum of their costs, then merges the pairs `(f_i, p_i)` on their stems
into `(P, F)`, from `(1, 0)` by `(P, F) ↦ (P p_i, F p_i + P f_i)`, at a cost of `4` per subtree
(`mergeChildren`), and the node gets `(s F, (1 - s) + s P)`, at a cost of `7`.
