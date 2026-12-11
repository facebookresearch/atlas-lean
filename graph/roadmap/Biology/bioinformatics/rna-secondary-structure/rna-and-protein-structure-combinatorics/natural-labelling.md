# Natural labelling

The labelled tree that gives each vertex of the tree `t` of height `h`,
at depth `d` and the `i`-th from the left among the vertices of depth `d`, the label
`naturalLabel h d i`. For a P-unsaturated perfect floral tree of height `n + 1` this labels the
vertices of depth `n + 1` with `A` if `n + 1` is even and `C` if it is odd, the other vertices of
even depth from left to right alternately `AU` and `UA`, and those of odd depth alternately `GC` and
`CG` (Jedwab, Petrie and Simon, *Theoret. Comput. Sci.* 833 (2020) 147–163, Definition 3.2). The
vertices are visited in preorder, which meets the vertices of each depth from left to right, and
`seen d` counts those of depth `d` met so far.
