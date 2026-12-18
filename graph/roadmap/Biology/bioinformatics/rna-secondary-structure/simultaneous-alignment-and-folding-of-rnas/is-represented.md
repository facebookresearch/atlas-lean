# Represented position

Position `i` is represented for the pair `a` (Definition 3) if
`a.1 < i < a.2` and either `Pr[i ∈ loop(a) | A] ≥ θ₂`, or some candidate pair `(i', i)` with
`a.1 < i'` has `Pr[(i', i) ∈ loop(a) | A] ≥ θ₃`.

## Sources

- S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015), doi:10.1093/bioinformatics/btv185, Section 3.3.2, Definition 3.
