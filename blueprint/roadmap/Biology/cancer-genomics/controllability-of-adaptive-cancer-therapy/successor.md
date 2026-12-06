# Event successors of the population process

The cell counts after the event `(k, e)`
from `n`, with `δ_k = Pi.single k 1`: `n - δ_k` for a death (`e = 0`), `n + δ_k` for a division
into two type-`k` cells (`e = 1`), `n + δ_{(1, j)}` for a division with a resistant daughter
(`e = 2`, `k = (i, j)`) and `n - δ_k + δ_{(i, 1 - j)}` for a migration (`e = 3`); the
subtraction on `ℕ` is truncated at `0`.

## Sources

- F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142, S1 Text, section "Analysis", the events before Eq. (2).
