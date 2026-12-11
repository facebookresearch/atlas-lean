# Closed form of the intron Jaccard index

**Closed form of the intron Jaccard index** (Scheller et al. 2023). For an intron `j = (d, a)`
with `d ≠ a` and any finite set `I` of introns that contains the intron of every split read,
`J = s j / (∑_{j' ∈ L} s j' + ∑_{j' ∈ R} s j' + ∑_{t ∈ {d, a}} u t - s j)`, where `L` and `R` are
the introns of `I` with donor `d` and with acceptor `a`, `s j'` is the number of split reads that
map exactly to `j'` and `u t` the number of non-split reads that span the boundary at `t`. Both
sides are `0` when the denominator is.
