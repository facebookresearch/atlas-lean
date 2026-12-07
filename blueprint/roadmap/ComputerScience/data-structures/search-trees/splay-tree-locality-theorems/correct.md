# Correct

Set semantics of an operation on a tree `t`, read from the output trees of `step`.
For `access x`, `contains x t` is true exactly when `x ∈ t`, and the keys of the output
trees are exactly those of `t`. For `insert x`, the keys of the output trees are those of
`t` together with `x`; for `delete x`, those of `t` other than `x`. For `split x`, the
first part holds exactly the keys of `t` that are at most `x`, and the second part exactly
those greater than `x`.
