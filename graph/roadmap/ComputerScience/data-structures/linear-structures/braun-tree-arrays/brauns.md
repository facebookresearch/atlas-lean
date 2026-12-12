# Brauns

`brauns k xs`: the Braun trees on level `k` (book §11.5.3). Chops off
a prefix `ys` of length `min xs.length (2 ^ k)` from the input list,
recursively converts the remainder `zs` into the list `ts` of trees on
level `k+1`, and combines
them with `ys` via `nodes` (the first `2^k` trees of `ts` become left
children, the rest right children). The recursive result `ts` is bound
once with `let` and reused, so each level makes a single recursive call
(the cost model `Tbrauns` counts one recursive call per level).
