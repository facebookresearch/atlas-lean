# Individual fairness as a linear system with slack variables

A classifier
`M : V → O → ℝ` on a finite outcome set is individually fair with respect to a task metric `d`
if and only if its entries are nonnegative, each row sums to `1`, and there are slack values
`t x y a` with both sign bounds `M x a - M y a ≤ t x y a` and `M y a - M x a ≤ t x y a` and the
slack sum `∑ a, t x y a ≤ 2 * d x y` for all `x, y, a` (the slack form of Dwork et al.
(2012), Lemma 2.1, used here: the fair classifiers are the projections of the feasible
pairs).
