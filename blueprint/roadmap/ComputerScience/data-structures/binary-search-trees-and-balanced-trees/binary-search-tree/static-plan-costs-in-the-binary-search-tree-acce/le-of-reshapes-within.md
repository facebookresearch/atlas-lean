# Le of reshapes Within

A root-to-root reshaping walk can be paid for once, as part of the first access. The least
cost from `start` is at most `requests.length * target.tree.height + budget` if `start` can
be reshaped to `target` within `budget` primitive operations. This uses the same initial tree
in both the legal plan and the minimization.
