# Acost sum

The total amortized cost of a history for `A`, defined by
`acost_sum A (.T f ts) = acost A f (ts.map (state A)) +
(ts.map (acost_sum A)).sum`. This definition does not assume
well-formedness. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.)
