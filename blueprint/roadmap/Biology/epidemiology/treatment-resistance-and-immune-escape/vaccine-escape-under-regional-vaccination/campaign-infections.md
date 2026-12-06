# Infections during a regional vaccination campaign

With `K` regions of equal size, each a
fraction `1 / K` of the population, the infections during the campaign `[0, T]` under the
schedule `rate`, as a fraction of the whole population, are
`campaignInfections K T h p rate = (1 / K) ∑_{k=1}^K ∫ t in 0..T, infectionStream h p rate k t`.
Lean's conventions apply: `1 / 0 = 0`, and the integral of a function that is not interval
integrable is `0`.

## Sources

- X. Zhang et al. (2022), Section 2A ("Reducing the total number of infections"): the total number of wild-type infections during the vaccination campaign; Section 3: `K` identical regions.
