# Tlist fast rec eq

The one-step unfolding equation for `Tlist_fast_rec`. Let
   `us = ts.filter isNonLeaf`. Charge `ts.length + 2`. If `us` is
   nonempty, also charge `5 * (us.length + 1)` and recurse on
   `us.map BinaryTree.left ++ us.map BinaryTree.right`. This is a
   weighted level cost, not a count of recursive calls.
