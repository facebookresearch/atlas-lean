# Adjacent-pair inversions of a circular genome

For a circular genome with `N` regions in
the positions `ZMod N` (the source's positions `1, …, N`, with `N = 0`), `circularSwaps N` is the
set of the permutations `swap i (i + 1)`, `i : ZMod N`, each of which swaps the regions in the
adjacent positions `i` and `i + 1` (an inversion of two adjacent regions, their orientation
ignored). For `N ≥ 2` these are the transpositions `(i, i + 1)`; for `N = 1`, `swap 0 0` is the
identity.

## Sources

- S. Serdoz, A. Egri-Nagy, J. Sumner, B. R. Holland, P. D. Jarvis, M. M. Tanaka and A. R. Francis, "Maximum likelihood estimates of pairwise rearrangement distances", Journal of Theoretical Biology 423 (2017), 31–40, doi:10.1016/j.jtbi.2017.04.015; arXiv:1602.03962v3, Sections 2.1, 5 and 9.
