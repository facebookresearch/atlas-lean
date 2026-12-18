# First Join Prob

Let `b` list the positive descendant counts of the current reference blocks. When the
target is still a singleton and `b.length = r` with `r ≥ 1`, `firstJoinProb r b u` is the
probability under uniform pair joining that the target's first partner has `u` reference leaves.
Of the `(r + 1).choose 2` possible pairs, `b.count u` give an immediate hit; a pair of reference
blocks merges and the recursion continues. The recursion is defined for arbitrary lists and
returns zero when `r = 0`.
