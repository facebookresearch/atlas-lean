# Materializing an auxiliary tree

For weights in a monoid, unfold the supplied finite binary tree in the heap. An empty tree
imposes no condition. At each node the handle is allocated, its up-pointer is the supplied
pointer, its children are the roots of the two subtrees, and its weight agrees with the given
weight function. Its summary is the left cache times its weight times the right cache, with
identity for a missing child. Both subtrees are unfolded with this node as parent. The
conditions are local to occurrences: the same handle can occur in both subtrees.
