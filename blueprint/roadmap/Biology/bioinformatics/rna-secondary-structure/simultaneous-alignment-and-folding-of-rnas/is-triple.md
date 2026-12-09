# Structure alignment triple

`(S, T, Al)` is a structure alignment triple of `sA` and `sB`
(Definition 1, Sankoff's dependencies): `S` and `T` are secondary structures, `Al` is an alignment,
and every pair of `S` is covered (matched end to end with a pair of `T`) or is the branch of a
`2`-loop closed by a pair `p ∈ S` whose positions are all deleted, and symmetrically for `T`.
External pairs (whose parent is the pseudo pair) must be covered, as Section 2.1 requires.

## Sources

- S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015), doi:10.1093/bioinformatics/btv185, Section 2 ("Alignments"), Section 2.1 and Section 2.1.2, Definition 1.
