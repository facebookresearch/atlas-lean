# The function $\varphi$ on text positions

The cyclic predecessor in suffix-array order. For a valid text position `i`,
`(suffixArray s).idxOf i` is its inverse suffix-array rank `r`, and `varphi s i` is the text
position of row `r - 1`, or of the last row when `r = 0`.

Gagie, Navarro and Prezza (Section 3, Definition 2) define, for a one-based text `T[1..n]`
ending in a unique least symbol (Section 2), `φ(i) = SA[ISA[i] - 1]` if `ISA[i] > 1` and
`φ(i) = SA[n]` otherwise, so `φ(SA[1]) = SA[n]`. Here positions and ranks are zero-based
natural numbers below `s.length`, and `s` is any list over a linear order, with no terminator.

Its inverse laws and the interval walk are on [Cyclic predecessor and successor laws in suffix-array order](varphi-spec.md).

## Depends on

- [Suffix array](../../data-structures/tries-and-integer-dictionaries/suffix-array/suffix-array.md)

## Sources

- T. Gagie, G. Navarro and N. Prezza, *Fully Functional Suffix Trees and Optimal Text Searching in BWT-Runs Bounded Space*, JACM 67(1) (2020), arXiv:1809.02792, Section 3, Definition 2.
