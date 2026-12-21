# Structural tiling

`StructuralTiles catalog tile returnsValue greedy addr tree result
code cost` inductively chooses a member of the finite catalog matching the root of a well-sorted
closed tree. Its operands, including those covered by the root tile, must be expressions.
Hole number `i` is covered in the same mode at address `addr ++ [i]` with that address as its
result temporary. The whole tiling returns `some addr` for an expression root and `none` for a
statement root. The code concatenates the hole code left to right, then the template instantiated
at the matched tree, optional root result and ordered hole addresses. The cost adds the fixed
natural-number cost of each tile used, counted once per use. With no holes, the prefix code is
empty and its cost is zero. With an empty catalog there is no tiling. If `greedy = true`, the
root tile has maximal priority over all matching catalog entries (ties allowed), before testing
whether its holes can be tiled. No semantic claim about the templates is made by this relation.
