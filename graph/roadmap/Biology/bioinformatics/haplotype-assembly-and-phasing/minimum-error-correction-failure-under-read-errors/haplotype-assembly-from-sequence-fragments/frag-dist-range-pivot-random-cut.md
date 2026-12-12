# Range, pivot and random-cut bounds of the inter-fragment distance

The
inter-fragment distance lies in `[0, 1]`; two fragments sharing no covered
SNP are at the pivot distance `λ = 1/2`; and on the fuzzy conflict graph (the
complete graph on the fragments with edge weights `Δ`), a uniformly random cut
has expected weight half the total edge weight, hence at least half the max-cut
optimum: the average over all `2 ^ m` cuts is `totalWeight / 2`, and every cut
weighs at most `totalWeight`.

Each fragment is assumed to cover at least one SNP, so every union coverage count
is positive.

## Sources

- S. Mazrouee and W. Wang, "FastHap: fast and accurate single individual haplotype reconstruction using fuzzy conflict graphs", Bioinformatics 30(17) (2014) i371–i378, https://doi.org/10.1093/bioinformatics/btu442, Sections 2.2–2.4, Eq. (1)–(3) and Definitions 1–3.
