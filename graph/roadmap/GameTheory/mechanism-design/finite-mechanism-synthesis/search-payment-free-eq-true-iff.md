# Exact Dirac-witness correctness

For a normalized real prior `p` whose weights agree
pointwise with the table (`∀ r, p.weights r = (D.prior r : ℝ)`) and any charge weights `w`,
`D.searchPaymentFree k = true` iff there exists an outcome map `a` such that its zero-charge
Dirac rule is feasible for `D.allowR`, `D.valueR` and `D.outsideR`, and its real objective is at
least the threshold: `(k : ℝ) ≤ objective p D.scoreR w (diracRule a 0)`. Normalization of `p`
alone does not replace the pointwise matching hypothesis.
