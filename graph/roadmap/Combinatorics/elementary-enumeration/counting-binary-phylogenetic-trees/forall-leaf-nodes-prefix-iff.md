# The leaves below an internal node determine its ancestors

Let $t$ be a planar rooted
binary tree, $k$ the address of an internal node of $t$ and $v$ an address. Every leaf of $t$ that
descends from the node $k$ also descends from the node $v$ (or is it) if and only if $v$ is a
prefix of $k$, that is, the node $v$ is $k$ or one of its ancestors: below $k$ there are leaves on
both sides, so no node strictly below $k$ has all of them below it.
