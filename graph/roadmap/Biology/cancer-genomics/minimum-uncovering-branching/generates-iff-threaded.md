# Theorem 2 (ancestry-graph characterization)

For a frequency tensor `F`, a complete
perfect phylogeny tree `T` generates `F` if and only if `T`, with each edge labelled by the
descendant sets of its endpoints, is a threaded spanning tree of the multi-state ancestry graph
`G_F` and the multi-state sum condition holds.

The edge labels are fixed to the descendant sets of `T` itself, so threading clause (2) is
`vSet_subset_iff` and holds for every `T`. Freely chosen labels are not allowed: for labels
chosen freely among valid descendant set pairs, with the multi-state sum condition read on
those labels, the converse fails, as a tree can satisfy both conditions without generating `F`.

## Sources

- arXiv:1604.02605, Section 3.2, Theorem 2 (proof in Supplementary Section A.3).
