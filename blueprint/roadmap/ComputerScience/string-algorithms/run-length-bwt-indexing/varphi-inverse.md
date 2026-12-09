# Varphi Inverse

The cyclic successor in suffix-array order, the proposed inverse of `varphi` on valid text
positions: for a valid text position `i` of rank `r`, `varphiInverse s i` is the text position of
row `r + 1`, or of the first row when `r` is the last row.

Gagie, Navarro and Prezza, after Definition 2 of Section 3, give `φ⁻¹(SA[p]) = SA[p + 1]` for
the one-based suffix array of a text ending in a unique least symbol; as the inverse of the
permutation `φ`, it sends the last row `SA[n]` to the first row `SA[1]`. Here positions and ranks
are zero-based, and `s` is any list over a linear order.

## Sources

- T. Gagie, G. Navarro and N. Prezza, *Fully Functional Suffix Trees and Optimal Text Searching in BWT-Runs Bounded Space*, JACM 67(1) (2020), arXiv:1809.02792, Section 3, the paragraph after Definition 2.
