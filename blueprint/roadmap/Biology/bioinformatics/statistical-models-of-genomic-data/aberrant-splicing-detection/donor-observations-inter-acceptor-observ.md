# The common units are the junction observations of the intron itself

For an intron
`j = (d, a)` with `d ≠ a`, a unit is both donor-associated at `d` and acceptor-associated at `a`
exactly when it is the junction observation of a split read that maps to `j`: a junction
observation of another intron misses `d` or `a`, and boundary observations at `d` and at `a` are
distinct units. So the intron Jaccard index is the fraction of the units at `d` or `a` that support
splicing of exactly `j`.
