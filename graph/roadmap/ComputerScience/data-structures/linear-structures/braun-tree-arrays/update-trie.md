# Update trie

`update_trie bs x t`: Follow `bs` through existing nodes. At the end
of the path replace the current root by `x`; at the first `Leaf`,
return a singleton containing `x` and discard the remaining path.
This agrees with `update1 x (nat_of bs) t` (Exercise 11.5).
