# Round Law

The conditional law of the next round given the history `h`: draw efficiencies `η` from
`beliefLaw h`, allocate `x = allocation q V z η (rollingCap q h) budget`, the greedy allocation
with the rolling caps and the budget, then draw observations `y` from `observationLaw θ x`; the
round is `(η, x, y)`.
