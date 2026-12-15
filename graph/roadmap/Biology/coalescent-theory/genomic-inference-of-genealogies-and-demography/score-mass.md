# Score Mass

Conditional mass of output `q` given the daughter flags and durations. With rate `μ`, total
length `L`, single-hit length `c_q` and multiple-hit allocation probability `K_q`, the mass is
`1[q = none] exp(−μL) + μ c_q exp(−μL) + multiple(μL) K_q`. At nonnegative rate the three terms
respectively count no hits, exactly one hit (possibly invisible), and one shared allocation of all
multiple hits. Only the third term is scored by the kernel.
