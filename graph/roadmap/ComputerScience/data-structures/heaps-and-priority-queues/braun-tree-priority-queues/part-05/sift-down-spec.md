# Sift Down spec

Combined specification of `siftDown`: for a `braun` node `Node l a r`,
   `siftDown l a r` has numNodes `numNodes l + numNodes r + 1`, is `braun`, has
   multiset `{a} + (msetTree l + msetTree r)`, and is a heap whenever
   `l` and `r` are heaps. The corollaries below are its projections.
