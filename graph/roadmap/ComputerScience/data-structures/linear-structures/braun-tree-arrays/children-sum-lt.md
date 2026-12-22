# Children sum lt

The children of the non-`Leaf` trees in `ts` have strictly smaller
total numNodes (the termination argument for `list_fast_rec`), provided
at least one tree is non-`Leaf` (`ts.filter isNonLeaf ≠ []`): an
all-`Leaf` list has total numNodes 0 on both sides.
