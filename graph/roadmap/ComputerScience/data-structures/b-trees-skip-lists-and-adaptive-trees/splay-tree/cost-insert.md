# Cost of the book's insert

The cost of `SplayTree.nipkowInsert x t`: the cost
of the splay; the rebuilding of the tree around the new root is free, as in Nipkow's
time function `Tinsert = Tsplay` (FDSA Appendix B.9). It charges the book's
splay-then-rebuild: `SplayTree.insert x t` is the same tree (`insert_eq_nipkowInsert`),
but the `split` that `SplayTree.insert` performs instead of the rebuild is not charged.
Exception: on the empty tree this cost is `1` (a splay with no rotations still costs
one), whereas the reference's time function `Tinsert` is `0` there. On nonempty
input, both models charge only the splay, but count it differently: this model counts
individual rotations (with a minimum of one), whereas the reference counts
time-function steps.
