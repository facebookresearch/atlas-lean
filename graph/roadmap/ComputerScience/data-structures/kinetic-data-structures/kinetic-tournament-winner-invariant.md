# Valid tournament certificates determine the subtree winners

In a kinetic tournament, if every current comparison certificate holds at a given time, the point stored at each node is the greatest point among that node's leaves in the tournament order. In particular, the root stores a point that attains the numerical maximum, using the tournament's tie rule.

The claim holds at a leaf by initialization, and induction on subtrees gives it at an internal node: its two child winners are greatest on their respective disjoint leaf sets, and the certificate chooses the greater of the two. Each child subtree is smaller, so this proves the claim at all nodes.

## Depends on

- [Kinetic tournament for affine trajectories](kinetic-tournament.md)

## Sources

- L. J. Guibas, "Kinetic data structures: a state of the art report", §§2 and 5. <https://doi.org/10.1201/9781439863886-22>
