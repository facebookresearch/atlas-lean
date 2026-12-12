# Total split Trials le

If every vertex of the first tree has at most `d₁` children and every vertex of the second
at most `d₂`, then the split-trial counts summed over all `(n + 1)(m + 1)` vertex pairs are at
most `(n + 1)(m + 1) · K(d₁, d₂)`, with `K` as in `branches_le`. This counts trial indices, not
score evaluations, table construction or the operations of a solver.
