# Row Major permute Matrix eq sum rotations

In a nonempty square over a semiring, a packed position permutation is a sum of masked
rotations. At output slot `s` the coefficient is `1` if the displacement matches and `0`
otherwise; no offset outside `diagonalOffsets p` is needed.
