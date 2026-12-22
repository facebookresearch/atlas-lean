# Mset sift Down

Sifting down preserves the multiset: `msetTree (siftDown l a r) = {a} + (msetTree l +
   msetTree r)` when `Node l a r` is `braun`.
