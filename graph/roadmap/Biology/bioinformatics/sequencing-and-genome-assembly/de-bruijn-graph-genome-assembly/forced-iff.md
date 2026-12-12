# Forced steps are internal nodes of in- and out-degree one

For a finite set `K` of words
and words `u`, `v`, the step `u → v` is forced in the node-centric de Bruijn graph of `K`
(`CompactedDeBruijn.Forced`) exactly when `u` and `v` lie in `K`, `u.tail = v.dropLast`, and, in
the edge-centric de Bruijn graph of `K` (one edge from `w.dropLast` to `w.tail` for each `w ∈ K`),
the node `u.tail` is the start of exactly one edge and the end of exactly one edge.

## Sources

- A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods, Preliminaries (a unitig is a path whose internal nodes have in- and out-degree one).
