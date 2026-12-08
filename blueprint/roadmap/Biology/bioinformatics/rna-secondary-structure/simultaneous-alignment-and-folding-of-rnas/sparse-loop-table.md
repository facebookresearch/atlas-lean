# Sparsified loop matrix

The loop matrix `M^{ab}` of SPARSE for the loops closed by `a` and
`b`: the base match of positions `i = a.1 + x` and `k = b.1 + y` is enabled when both are unpaired
in their loops with probability at least `θ₂` (C2), and the match of a candidate pair `a₁` ending at
`i` with a candidate pair `b₁` ending at `k` when both lie in the loops with probability at least
`θ₃` (C1, C3); it scores `σ i k` and `score a₁ b₁` (the source's `D(a₁, b₁) + Ψ_{a₁} + Ψ_{b₁}` plus
the scores of the matched ends).

## Sources

- S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015), doi:10.1093/bioinformatics/btv185, Section 3.2 and Section 3.3.1.
