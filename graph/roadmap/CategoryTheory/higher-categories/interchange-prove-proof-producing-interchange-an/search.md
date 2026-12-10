# Search

Find a sequence of permitted adjacent transpositions carrying `cur` to `target`.

`fuel` bounds recursion depth; `k` is the next position to match; `acc`
accumulates performed swaps. In strict mode the bubbled candidate's resulting
`pos` is compared with `target[k].pos` after bubbling, because earlier layers
may alter widths.
