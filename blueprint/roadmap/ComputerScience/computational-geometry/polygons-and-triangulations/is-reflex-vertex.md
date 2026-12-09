# Is Reflex Vertex

Vertex `i` of `v` passes the reflex test when
`signedArea2 v · cross (vᵢ − vᵢ₋₁, vᵢ₊₁ − vᵢ) < 0` (indices modulo `n`): the turn at `vᵢ` has
the sign opposite to the shoelace area. For a simple polygon this test is meant to pick out the
reflex vertices (interior angle greater than `π`); this declaration does not prove that.
