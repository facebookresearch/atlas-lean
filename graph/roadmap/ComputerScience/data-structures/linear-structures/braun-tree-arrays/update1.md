# Update1

`update1 x i t`: replace the element at 1-based index `i` by `x`; if
`i = |t| + 1`, append `x` (11.5); the `Leaf` case creates the new node.
Argument order `(x, i, t)` differs from the book/Isabelle `(i, x, t)`.
Both the in-range replacement and the append need the Braun hypothesis
(see `list_update1`, `list_add_hi`): on a non-Braun tree `update1` at
`|t| + 1` can overwrite an existing node instead of appending.
