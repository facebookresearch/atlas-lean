# Vertical Ray Parity

Returns `true` exactly when an odd number of members of `edges` meet the open upward ray
`{p | p.1 = q.1 ∧ q.2 < p.2}`. The ray excludes `q`, and each index is counted once, even if
its set meets the ray at more than one point.
