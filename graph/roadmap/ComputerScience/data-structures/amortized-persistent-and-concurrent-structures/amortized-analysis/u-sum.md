# U sum

The total bound assigned to a history for `A`, defined by
`U_sum A (.T f ts) = A.U f (ts.map (state A)) +
(ts.map (U_sum A)).sum`. This definition does not assume
well-formedness. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.)
