# Canonical decision tree of a sequence

Build the tree of the first formula and, at
each leaf, restrict the remaining sequence by the answers along the path and recurse. The
nodes built while a formula's tree is under construction are attributed to that formula's
index. The `fuel` bounds both the per-formula trees and the sequence recursion; fuel `n + m
+ 1` (for `n` variables and `m` formulas) is never exhausted. The tree of the empty sequence
is a leaf by convention.
