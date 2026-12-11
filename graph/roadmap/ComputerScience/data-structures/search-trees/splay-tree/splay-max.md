# Splay Max

Splay the rightmost key to the root (Nipkow's `splay_max`, FDSA §21.1); when the
tree is `Ordered`, the rightmost key is its maximum.
The recursion descends two levels down the right spine per step. No ordering
is needed: the operation only follows the right spine. The `.nil` branch of
the match is the zig case: it is taken exactly when `rr` is empty, so
`splayMax rr = .nil`, and it rotates `rk` to the root (AFP's `CD = Leaf`
branch); the other branch applies the two-level step when `rr` is nonempty.
