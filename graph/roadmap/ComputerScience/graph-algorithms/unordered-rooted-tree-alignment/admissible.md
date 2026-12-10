# Admissible

Test both projections of the *same* common tree. Each has a single top vertex and no
repeated vertex. Global projections must cover all vertices; local ones need only follow
actual parent edges below the chosen top. A joined block must face an ordinary incoming arc,
not a gap, another join, or a projected root.

This is a variant of the source's alignment. Hufsky et al. project by contracting the edges
that end at gap-labelled nodes, so the common root must carry the roots of both inputs. Here
each projection only needs a unique top of its own, so a projection's top may sit below gap
columns at the common root (leading gaps). For example, two single-vertex inputs are aligned
by an edge from the column `(left root, gap)` to the column `(gap, right root)`. `optimum`
maximizes over alignments admitted by this variant.
