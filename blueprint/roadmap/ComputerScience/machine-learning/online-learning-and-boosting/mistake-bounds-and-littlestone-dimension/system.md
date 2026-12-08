# WINNOW1 system

Weights and predictions of WINNOW1 with promotion
factor `α`, threshold `θ` and fixed tie rule `tie`, over instances in
`{0, 1}ⁿ`: weights start at `1` (`init`), stay nonnegative (`nonneg`),
predict by comparing the active weight sum to `θ` (`predict_eq`), and change
only on mistakes and only on active variables, by promotion or elimination
(`update`).
