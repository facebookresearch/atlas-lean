# Minimum perfect matchings cost at most half a tour

For a well-formed symmetric TSP
instance whose costs satisfy the triangle inequality, a closed walk visiting every vertex,
and an even-cardinality vertex set `O`, every minimum-weight undirected perfect matching on
`O` has twice its cost at most the walk's cost.

This is the exact natural-number-cost instance of the metric matching bound, using the
instance model underlying `tspDec`. Costs are nonnegative by their type, and `WellFormed`
supplies a nonempty finite vertex set, symmetry and zero diagonal. The walk may repeat
vertices; `TourLength` includes its return edge. The set `O` may be empty. Minimum weight
is taken over all fixed-point-free involutions on `O`, with each pair counted once.
`Cslib.Algorithms.Lean.MetricTSP.two_nsmul_weight_le_tourCost` proves the bound for a cost
function on any vertex set, where a perfect matching is given by the first entries of its pairs
and a bijection to the second ones.

## Sources

- N. Christofides, "Worst-Case Analysis of a New Heuristic for the Travelling Salesman Problem", technical report 388, Graduate School of Industrial Administration, Carnegie-Mellon University, 1976; D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011.
