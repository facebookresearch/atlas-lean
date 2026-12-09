# Total Area

The sum, over pairs `i < j < n` of tip indices, of `|a| + |b|` minus twice the length of their
longest common prefix (`commonEvents a b`) with its last entry removed, in ℕ with truncated
subtraction, where `a` and `b` are the lineages of tips `i` and `j` in `t`. On a tree with `n`
leaves whose internal labels are distinct this is the total edge-count distance over unordered pairs
of distinct tips; this definition does not prove that.
