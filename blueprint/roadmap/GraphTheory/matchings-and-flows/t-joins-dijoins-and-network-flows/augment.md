# Augment

Augment `f` along `(vv, dir)` of length `n` by `δ`: the value at `(a, b)` is `f a b` plus `δ`
for each index `i < n` with `dir i = true`, `vv i = a` and `vv (i + 1) = b`, minus `δ` for each
index `i < n` with `dir i = false`, `vv i = b` and `vv (i + 1) = a`. So `δ` is added on each forward
arc and subtracted on each backward arc of the path, counted with multiplicity.
