# Extract

The collision candidate extracted from an adversary output `(c, i, (x, π), (x', π'))`: the
first pair of distinct inputs of `H` with equal outputs met when walking the paths of `x` and `x'`
from position `i` in lockstep (`MerkleTree.findCollisionAux`), or the non-collision
`((x, x), (x, x))` if the walk meets none. The commitment `c` is not used.
