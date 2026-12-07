# Level Rook zone invariant

For `m > 0` and a nonempty board with weakly increasing column heights, the m-level rook
polynomial equals the zone product at every integer `x`. If the last column has height `h`,
let `R` be the sum of `b_i % m` over columns with `b_i / m = h / m`. The contribution from
placements occupying level `h / m` equals `R` times the zone product with the last column's
factor omitted.
