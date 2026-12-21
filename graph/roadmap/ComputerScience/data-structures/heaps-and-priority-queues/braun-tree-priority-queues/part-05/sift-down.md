# Sift Down

Sift the element `a` down through the children `l`, `r`. An empty
   left child gives the singleton `a`. For `l = Node Leaf x u` and
   `r = Leaf`, return a two-node tree with the smaller of `a, x` at the
   root and the larger at its left child, without recursing; the
   supplied subtree `u` is ignored in that equation. In the remaining
   equations, keep `a` at the root when it is `≤` the relevant child
   root or roots; otherwise swap `a` with the chosen child root and
   recurse into that child. The result is defined for arbitrary `l`,
   `r` (see the totalisation note in the module header); its correctness needs the
   `braun` parent hypothesis (`siftDown_spec`). Well-founded recursion
   on `numNodes l + numNodes r` (the tighter measure
   `max (height l) (height r)` is used for the running-time bound in
   `T_siftDown_le` below).
