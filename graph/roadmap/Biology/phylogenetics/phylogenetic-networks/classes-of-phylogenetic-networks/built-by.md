# Built By

Build from a single root arc to `z`, processing pairs from right to left. For `(x,y)`,
`y` must already be present. If `x` is absent, attach it beside `y`. Otherwise add an arc
from a tree vertex above `y` to a reticulation above `x`. Each attachment subdivides the
corresponding leaf arc unless the rule requires reusing the parent. The three flags require
reuse, when the parent has the right type, of the tree parent for a new leaf, the reticulation
for an existing leaf, and the tree parent for an existing leaf, respectively. Fresh names are
arbitrary. For a nonempty sequence, `z` must be the second entry of the last pair.

## Sources

- [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment* (Definitions 5–8)](<https://arxiv.org/abs/1812.08065v2>).
