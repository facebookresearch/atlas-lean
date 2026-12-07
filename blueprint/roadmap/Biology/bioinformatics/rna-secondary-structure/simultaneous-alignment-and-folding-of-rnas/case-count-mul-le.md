# Quadratic time

For thresholds in `[0, 1]`, the number of recursion cases SPARSE evaluates,
times `θ₁² min(θ₂, θ₃)²`, is at most `15 n m`; so for thresholds in `(0, 1]` it evaluates at most
`15 n m / (θ₁² min(θ₂, θ₃)²)` recursion cases.

## Sources

- S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015), doi:10.1093/bioinformatics/btv185, Section 3.3.3, Theorem 1.
