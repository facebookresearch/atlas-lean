# Relation Cover

Suppose every `x : X` is related by `R` to at least `v` elements of `Y`.
If `card X * (card Y - v) ^ m < card Y ^ m`, there is a finset of at most `m` elements of
`Y` containing a related element for every `x`. The proof counts tuples that miss some `x`
and takes the image of a tuple outside that union.
