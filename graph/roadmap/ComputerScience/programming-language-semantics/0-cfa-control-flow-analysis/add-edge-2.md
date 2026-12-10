# Charged edge insertion

`addEdge s x y` tests whether `x ≠ y` and `y` is not yet a
successor of `x`. If so, it adds `y` to the successors of `x`, starting from charge `4`, and
then adds every token of `x.sol` to `y` with `addToken`, charged as a `fold`. Otherwise it
returns `s` with charge `2`.
