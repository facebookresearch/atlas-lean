# Closing pair of the loop of a position

`InLoop P c k` says that `c` is the parent of
position `k` in `P`, i.e. `k` lies in the loop closed by `c`. For `c = some p`, the pair `p ∈ P`
strictly contains `k` and no pair `q ∈ P` lies strictly between them, `p.1 < q.1 < k < q.2 < p.2`.
For `c = none`, the pseudo pair closing the external loop, no pair of `P` strictly contains `k`. For
a pair `q ∈ P`, `InLoop P c q.1` says that `q` lies directly in the loop closed by `c` (the parent
of a pair is the parent of its left end).

## Sources

- S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015), doi:10.1093/bioinformatics/btv185, Section 2 ("RNAs" and "Loops").
