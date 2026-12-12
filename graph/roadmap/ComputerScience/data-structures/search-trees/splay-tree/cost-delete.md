# Cost of `delete`

The cost of `SplayTree.delete x t`: the cost of the splay,
plus the cost of `splayMax` on the left subtree when `x` is found (Nipkow, FDSA §21.1).
