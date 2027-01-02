# Properties of maximum-diversity soft clustering

Maximum-diversity soft clustering has the stated full-count objective and the unique
entropy-regularized assignment update with counts frozen, together with the spherical centroid
update. A batch function represents one-hot labels. Counts from other cells are the instance
`s = univ.erase i` of `observed` and `expected`, retaining the full-data batch frequencies.
The selected batch row must have positive counts, which can fail for a singleton batch after
removing its cell. Other batch rows may be empty.

At zero diversity weight and fixed embeddings and centroids, the low-temperature limit is
uniform on all nearest centroids, hence one-hot when the nearest centroid is unique; the
high-temperature limit is uniform on all clusters. Normalization requires a nonzero resultant;
when it vanishes, every unit centroid has the same loss. These are individual update statements,
not convergence or global optimality of alternating updates for the joint problem. The formulas
hold without the assumption that there is a cell.

## Sources

- I. Korsunsky, N. Millard, J. Fan et al., "Fast, sensitive and accurate integration of single-cell data with Harmony", Nature Methods 16 (2019), 1289–1296, Supplementary Note 1, Section 2, Equations (1)–(8), Algorithm 2, https://doi.org/10.1038/s41592-019-0619-0.
