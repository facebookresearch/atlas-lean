# Num Merge Seqs

`d_{uv} = ∏_{i = v + 1}^{u} C(i, 2)` (Wu 2016, eq. (3), with the limits of the printed product
corrected, as in its description in words and in Degnan and Salter 2005): for `v ≤ u`, the number
of sequences of pairwise mergers that take `u` lineages to `v` lineages (`0` for `v = 0 < u`). For
`v > u`, where no sequence exists, the empty product `1` is a convention; such counts do not occur
on the branches of a coalescent history.
