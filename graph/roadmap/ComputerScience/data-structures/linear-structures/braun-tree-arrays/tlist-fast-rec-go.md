# Tlist fast rec go

`Tlist_fast_rec_go fuel ts`: `Tlist_fast_rec` with an explicit fuel bound
(structural recursion on `fuel`, as for `list_fast_rec_go`). Zero fuel
costs zero. With positive fuel, let `us = ts.filter isNonLeaf` be the
non-leaf trees in the current forest and charge `ts.length + 2`. If `us`
is nonempty, also charge `5 * (us.length + 1)` and recurse with one less
unit of fuel on `us.map BinaryTree.left ++ us.map BinaryTree.right`.
