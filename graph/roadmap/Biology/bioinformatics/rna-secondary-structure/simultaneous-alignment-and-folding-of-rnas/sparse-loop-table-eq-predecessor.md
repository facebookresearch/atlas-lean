# Lemma 1 for SPARSE

Every entry of the sparsified loop matrix is the entry at the
predecessors, for the represented positions of `a` and `b`, plus the gaps:
`M^{ab}(i, k) = M^{ab}(i*, k*) + (i - i*) γ + (k - k*) γ`, here in offsets.

## Sources

- S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015), doi:10.1093/bioinformatics/btv185, Section 3.3.2, Lemma 1.
