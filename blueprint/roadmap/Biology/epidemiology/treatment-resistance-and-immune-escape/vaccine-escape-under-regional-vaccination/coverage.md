# Vaccine coverage of a region under a regional vaccination schedule

For a schedule
`rate`, which gives region `k` the vaccination rate `rate k s` at time `s` (a fraction of the
region's population per unit time), the coverage of region `k` at time `t` is its cumulative
vaccination since the campaign starts at time `0`: `coverage rate k t = ∫ s in 0..t, rate k s`.
The interval integral is oriented (`∫ s in 0..t = -∫ s in t..0`), and it is `0` when `rate k`
is not interval integrable between `0` and `t`.

## Sources

- X. Zhang et al. (2022), Section 3 ("SIR model with regions and mutations"), equations W5 and W6: the vaccinated fractions of region `k` grow at the total rate `v_k(t)`.
