# Infection stream of a region during a regional vaccination campaign

Under the schedule
`rate`, region `k`'s wild-type infections arrive at the constant rate `h` (a fraction of the
region's population per unit time) while its coverage is below the target coverage `p`, at
which it reaches herd immunity, and stop once its coverage reaches `p`:
`infectionStream h p rate k t` is `h` if `coverage rate k t < p` and `0` otherwise. The stream
of region `k` depends on its own coverage only: there is no infection between regions.

## Sources

- X. Zhang et al. (2022), Section 2 (opening): adaptive social distancing keeps the rate of new infections of each region constant until the region reaches herd immunity; Section 2A ("Reducing the total number of infections"): the stream of infections of a region that reaches herd immunity ceases; Section 3: the rate `h` is a proportion of each region's population per unit time. Taking the target coverage `p` as the level of herd immunity and leaving out infection between regions are original to this formalization.
