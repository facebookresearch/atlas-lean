# Projection To Filtration

The projection into stage `F_m^q` applies the exterior-product equivalence,
filters its coordinates by first weight at least `q` using `DFinsupp.filterLinearMap`,
and applies the inverse equivalence. Its values are restricted to that stage.
