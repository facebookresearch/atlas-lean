# Separators lie above their node

Every position `y` of the separator of `x` is a proper
ancestor of `x`: its rank is larger and `x` lies in the subtree of `y`. So when the nodes are
visited by decreasing rank (preorder), the separator of `x` has been assigned before `x`.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Algorithm 2 and its caption (preorder processing).
