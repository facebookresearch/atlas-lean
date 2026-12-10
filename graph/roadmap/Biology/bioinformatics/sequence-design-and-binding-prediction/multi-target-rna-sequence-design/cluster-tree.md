# Cluster tree in elimination form

A rooted tree whose nodes are the positions `Fin n` and a
root `r` (written `none`), each node `x` introducing the position `x`: its bag is
`χ(x) = {x} ∪ sep x`, where `sep x` is its separator with its parent. A rank increases from each
node to its parent, so following parents always reaches `r`; the children of `r` have empty
separators (the bag of `r` is empty); and the separator of a node lies in the bag of its parent.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function and stochastic backtracking" (cluster trees and their assumed properties).
