# Sub Size

Subtree node count at position `i`: a leaf step or an out-of-range index
counts `1`; a resolve step with smaller parents counts `1` plus the counts of
its children. A resolve step with a non-smaller parent is invalid data and its
value `1` is a don't-care default, as is the out-of-range value `1`.
