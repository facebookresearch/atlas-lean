# Union

`union` (book Fig. 10.3): divide and conquer on the first tree,
splitting the second at each pivot. Both base cases of Fig. 10.3 are
equations: `union Leaf t₂ = t₂` *and* `union t₁ Leaf = t₁` (the second
one matters: without it `union t Leaf` would be rebuilt via `join`,
which need not return `t` — e.g. red–black `join` repaints the root).
