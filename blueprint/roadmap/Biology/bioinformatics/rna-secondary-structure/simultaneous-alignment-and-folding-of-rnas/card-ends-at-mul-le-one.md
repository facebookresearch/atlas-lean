# Candidates per right end

For every position `i`, the number of candidate pairs ending at
`i`, times `θ₁`, is at most `1`: `((E.endsAt θ₁ i).card : 𝕜) * θ₁ ≤ 1`. Background: for `θ₁ > 0`
this leaves at most `1 / θ₁` candidate pairs ending at `i` in each sequence; see `caseCount_mul_le`
for the bound on the total number of recursion cases.

## Sources

- S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015), doi:10.1093/bioinformatics/btv185, Section 3.3.3.
