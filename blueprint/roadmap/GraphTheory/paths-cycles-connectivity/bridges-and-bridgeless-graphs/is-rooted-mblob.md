# Is Rooted MBlob

An **`m`-blob** of a graph rooted at `r` (Allman–Baños–Mitchell–Rhodes 2023, Definition 7): a
blob with exactly `m` incident cut edges that does not contain the root, or with exactly `m - 1`
incident cut edges that contains it (the count plus one is `m`, rather than the count is `m - 1`
in truncated subtraction, so that no blob containing the root is a `0`-blob). The count is a
cardinality in `ℕ∞`, so a blob with infinitely many incident cut edges is an `m`-blob for no `m`.
So the root of a rooted binary tree, with its two cut edges, is a trivial `3`-blob. When `r` is not
a vertex of `G`, no blob contains it, and every blob is counted as in `Graph.IsMBlob`.
