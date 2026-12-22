# Ov Field

The Optimal Velocity field in headway and velocity coordinates on a ring of `N` vehicles:
`ovField N α V (h, v) = (fun i => v (finRotate N i) - v i, fun i => α * (V (h i) - v i))`,
where `finRotate N` is the cyclic successor.
