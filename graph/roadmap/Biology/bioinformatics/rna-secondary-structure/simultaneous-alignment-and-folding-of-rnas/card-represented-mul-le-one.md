# Each position is represented for few pairs

For every position `i`, the number `#sp_A(i)` of
candidate pairs `a` for which `i` is represented, times `min θ₂ θ₃`, is at most `1`: the represented
events have probability at least `min θ₂ θ₃` each and are disjoint over `a`.

## Sources

- S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015), doi:10.1093/bioinformatics/btv185, Section 3.3.3, proof of Theorem 1.
