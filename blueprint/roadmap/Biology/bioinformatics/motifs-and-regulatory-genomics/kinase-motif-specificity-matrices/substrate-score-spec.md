# Column sums, background peptides and log-additivity of the substrate score

**Column sums, background peptides and log-additivity of the substrate score** (Johnson et al.
2023, Methods, "Matrix processing" and "Substrate scoring"). Let `P` be a densitometry matrix with
rows indexed by residues `a : A` and columns by the finitely many positions `j : J`, let
`R : Finset A` be the randomized residues, let `M a j = P a j / ∑ b ∈ R, P b j` be the specificity
matrix, and let `q : A → ℝ` be a background. Then:

1. in every column `j` whose total randomized signal `∑ b ∈ R, P b j` is nonzero, the randomized
   entries of `M` sum to one, `∑ b ∈ R, M b j = 1`;
2. for a substrate peptide `s : J → A` with `q (s j) ≠ 0` at every position, if the residues of
   `s` are exactly as frequent as background at every position, `M (s j) j = q (s j)`, then its
   score `substrateScore P R q s` is `1`;
3. for such a peptide with `M (s j) j ≠ 0` at every position, the natural logarithm of its score
   is the sum of the per-position log-odds:
   `Real.log (substrateScore P R q s) = ∑ j, Real.log (M (s j) j / q (s j))`.
