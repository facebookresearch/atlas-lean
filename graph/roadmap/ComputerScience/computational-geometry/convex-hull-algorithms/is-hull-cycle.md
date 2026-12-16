# Is Hull Cycle

A valid hull-algorithm output for vertices `V` with hull `K`: a duplicate-free
counterclockwise vertex cycle covering `V`. Each consecutive edge and the closing
edge (reached by folding the head back under the tail) keeps `K` on its left,
matching the `planarConvexHull` boundary specification.
