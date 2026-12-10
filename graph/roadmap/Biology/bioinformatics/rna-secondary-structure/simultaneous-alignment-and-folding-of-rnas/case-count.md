# Evaluated recursion cases

The number of recursion cases SPARSE evaluates, one unit per
case: at each stored entry of an `M` matrix three cases plus one per pair of candidate pairs ending
at its positions, three cases per entry `D(a, b)`, and at each represented entry of `I_A^{ab}` or
`I_B^{ab}` one case plus one per candidate pair ending at its position.

## Sources

- S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015), doi:10.1093/bioinformatics/btv185, Section 3.2 and Section 3.3.3, proof of Theorem 1.
