# Block Freq

The constant `p_α(r) = α (1 - α)^{(r-1)} / r!` for blocks of size `r ≥ 1` (Pitman 2006,
§3.3; Bercu and Favaro 2024, (8)), where `x^{(m)} = x (x + 1) ⋯ (x + m - 1)` is the rising
factorial (`ascPochhammer`). The subtraction `r - 1` is truncated, so `r = 0` gives `α`, a
value with no meaning here.
