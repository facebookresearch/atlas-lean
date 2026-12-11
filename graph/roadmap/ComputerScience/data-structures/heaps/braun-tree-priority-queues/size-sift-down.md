# Size sift Down

Sifting down preserves the numNodes:
   `numNodes (siftDown l a r) = numNodes l + numNodes r + 1` when `Node l
   a r` is `braun`.
