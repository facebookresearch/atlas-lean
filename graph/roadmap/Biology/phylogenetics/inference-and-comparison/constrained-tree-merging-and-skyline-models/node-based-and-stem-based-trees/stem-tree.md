# Stem Tree

Canonical representatives of planted edge-labelled trees, up to label-preserving isomorphism.
The root is `none`; `some i` identifies the child of the edge labelled `i.val + 1`, rather than
a retained vertex label. Thus there are `n + 1` vertices, and each edge is indexed by its child.
