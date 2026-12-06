# Exact Mate Square

A Cartesian square gives an exact mate square for `Over.map g ⊣ Over.pullback g` and
`Over.map i ⊣ Over.pullback i`. Its left cell is `(chosenLeftBC h).symm`, and its right cell
is `(chosenPullbackSquare h.toCommSq).symm`, with the given vertical pullbacks selected by the
caller and the horizontal pullbacks limit-chosen.
