# Overlap of two strings by a length

`OverlapsBy x y i` holds when `0 < i`, `i ≤ |x|`, `i ≤ |y|` and the length-`i` suffix of `x`
equals the length-`i` prefix of `y`, that is `x.drop (|x| - i) = y.take i`.

## Sources

- R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap digraphs*, arXiv:1504.04616 (2015), Section 2.
