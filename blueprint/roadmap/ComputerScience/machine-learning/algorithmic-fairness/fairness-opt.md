# Optimal value of the fairness program

For a task metric `d` and a loss `L` on finite
sets, `fairnessOpt d L` is the infimum of `expectedLoss L M` over the classifiers `M` that are
individually fair with respect to `d` (Dwork et al. (2012), Figure 1, the value `opt(I)` for
`D = D_tv`). When no classifier is individually fair the value is the totalization `0`, the
infimum of the empty family.
