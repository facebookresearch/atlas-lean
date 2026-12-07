# Expected number of fatal infections over `n` days

Let `μ` be a probability measure.
Suppose that on each day `i` of `n` days an individual acquires an infection, the measurable event
`infected i`, with probability `D`, and that the infection is fatal, the measurable event
`fatal i`, with conditional probability `C` given `infected i`: the case fatality (a conditional
probability given an event of probability `0` is `0`). Then the expected number of days on which
the individual acquires a fatal infection, `𝔼[∑ i, 1_{infected i ∩ fatal i}]`, is `n D C`. The
events need not be independent: this is linearity of expectation. With `n = 365` the expected
number of fatal infections over a year is `365 D C`; with `n = 335`, over the days of a year
outside a `30`-day window, it is `335 D C`.

COVIDSurg Collaborative and GlobalSurg Collaborative, Br. J. Surg. 108 (2021), 1056–1063,
Methods: the terms `D × 365 × C` and `D × 335 × C` of the two displayed equations for the number
needed to vaccinate.
