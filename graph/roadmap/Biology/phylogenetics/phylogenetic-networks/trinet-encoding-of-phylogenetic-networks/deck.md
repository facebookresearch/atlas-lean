# Deck

For a binary tree-child network `N` with `ℓ` labelled leaves, the set of all presentations
of its proper subnetworks obtained by deleting a nonempty set `D` of arcs into reticulations,
at most one per reticulation. The predicate `allow` filters by `D` and the resulting level.
Both endpoints of every deleted arc are suppressed, dropping the root if it becomes unary.
The remaining vertices are numbered bijectively, preserving leaf labels. Two remaining vertices
are joined by an arc exactly when a nonempty directed path of undeleted arcs connects them
with only removed vertices in its interior. The result must be a binary network. Different
choices giving isomorphic subnetworks contribute the same set of presentations.

## Sources

- [Y. Murakami et al., *Reconstructing Tree-Child Networks from Reticulate-Edge-Deleted Subnetworks* (Definitions 3 and 5–6, Corollary 3) (not read; unverified)](<https://doi.org/10.1007/s11538-019-00641-w>).
