# Mset merge

The multiset of a heapMerge is the sum of the multisets of the arguments, when the arguments are
   the children of a `braun` node: if `braun (Node l a r)` then `msetTree (heapMerge l r) =
   msetTree l + msetTree r`.
