# Is WDCJ

One wDCJ transforms the weighted genome `g = (G, w)` into the weighted genome `h = (H, w')`:
`g` and `h` are weighted genomes, `G` becomes `H` by one double cut and join (`IsDCJ`), every
adjacency of both `G` and `H` has the same size under `w'` as under `w`, and the total size is
unchanged, `∑ e, w' e = ∑ e, w e`.

Between perfect matchings a double cut and join cuts two adjacencies `ab` and `cd` and joins
`ac` and `bd` (or `ad` and `bc`), and the adjacencies of both `G` and `H` are those it does not
cut. So this is the wDCJ of Fertin, Jean and Tannier: the intergenes it does not cut keep their
sizes, and the two new intergenes get any sizes in `ℕ` adding up to `w(ab) + w(cd)`.
