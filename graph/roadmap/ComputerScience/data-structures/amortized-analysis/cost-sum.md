# Cost sum

The total actual cost of a history for `A`, as a real number,
defined by `cost_sum A (.T f ts) =
(A.cost f (ts.map (state A)) : ℝ) + (ts.map (cost_sum A)).sum`.
This definition does not assume well-formedness.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.)
