# Subtree at an address (specification)

`IsSubtreeAt tree address sub` holds when `sub`
is the subtree reached from the root of `tree` by following `address`, `false` for a left edge
and `true` for a right edge; it is `.nil` once the address leaves the tree. This is a `Prop`
specification of subtree navigation; any computable function realizing it lives in the proved
library.
