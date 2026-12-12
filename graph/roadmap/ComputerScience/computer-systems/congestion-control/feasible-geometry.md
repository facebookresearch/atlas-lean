# Geometry of the feasible rate allocations

For a rate network `N` (finitely many
sources and links, strictly positive capacities, nonnegative real routing coefficients), the
feasible set `N.feasible` is convex and is an intersection of finitely many closed linear
half-spaces. If every source's route is nonempty, it is bounded and is the convex hull of
finitely many allocations. It contains an allocation with every source rate strictly
positive. A source with empty route can be assigned any nonnegative rate in any feasible
allocation without changing the link loads `N.routing *ᵥ x`. The finite index sets may be
empty.

## Sources

- J.-Y. Le Boudec, *Rate adaptation, congestion control and fairness: a tutorial*, EPFL, version of 1 November 2021, §1.2.1, paragraph “Network model”, for the model; the statements here are consequences of that model, not results stated in that paragraph.
