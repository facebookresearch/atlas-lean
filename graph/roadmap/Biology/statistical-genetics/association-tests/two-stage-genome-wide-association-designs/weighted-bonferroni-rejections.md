# Weighted Bonferroni rejection set

The hypotheses rejected by the weighted Bonferroni
procedure at level `α` with weights `w`, given observed p-values `x`: those `j` with
`x j ≤ α * w j / m`. The rule is stated through the thresholds `α * w j / m`, so a hypothesis of
weight `w j = 0` has threshold `0`. For `w j > 0` it rejects `j` exactly when the weighted p-value
`x j / w j` is at most `α / m` (`mem_weightedBonferroniRejections_iff_div_le`). With `w = 1` it is
the Bonferroni rejection set `bonferroniRejections α x` (`weightedBonferroniRejections_one`).

Genovese, Roeder and Wasserman (2006), §5, write this set as `{j : P_j / W_j ≤ α / m}`.
