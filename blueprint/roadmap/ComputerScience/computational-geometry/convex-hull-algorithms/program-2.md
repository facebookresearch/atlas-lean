# Computation-tree programs

A program with `n` input coordinates and `m` preceding
arithmetic results is a YES (`true`) or NO (`false`) leaf, an arithmetic node whose sole
child sees one additional result, or a sign-test node with two children in the same scope
(first for a passing test, second otherwise). At each node, ancestor results are indexed
newest first.
